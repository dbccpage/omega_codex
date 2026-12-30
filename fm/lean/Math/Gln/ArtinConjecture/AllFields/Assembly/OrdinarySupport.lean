import Gln.ArtinConjecture.AllFields.Assembly.Support.ResolutionHeight
import Gln.ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import Gln.ArtinConjecture.AllFields.Assembly.Generic
import Gln.ArtinConjecture.AllFields.GaloisPoints.FlagClosure
import Gln.ArtinConjecture.AllFields.Assembly.StagewiseNullDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Places
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top
open ArtinSoluble Gal IsLocalRing
section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {W O : Type} [CommRing W] [IsCoef p W] [CommRing O] {n : ℕ}

def genAt (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Gal.Mat n O)ˣ) (le : F' ≤ F) : HeckeGen F' n → O
  | .coeff g i => (r (Fld.res le g)).charpoly.coeff i
  | .δ v _ i g => ((u v.place)⁻¹.1 * r (Fld.res le g) * (u v.place).1) i i
  | .η _ _ => 0

theorem charpolyRev_map' {B R ι : Type} [CommRing B] [CommRing R] [Fintype ι] [DecidableEq ι] (f : B →+* R) (M : Matrix ι ι B) :
    (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext1; simp

theorem flag_diag_conj {r : MatRep F.G (Fin (n + 1)) O} {u : Place p → (Gal.Mat n O)ˣ}
    (flag : ∀ w ∈ pPlaces p, ∀ g : F.G, (u ((g : 𝔾 p) • w))⁻¹.1 * r g * (u w).1 ∈ tri n O (up (F.prime w)))
    {w} (hw : w ∈ pPlaces p) (a g : F.G) (hg : g.1 • w = w) (i) :
    ((u (a.1 • w))⁻¹.1 * r (a * g * a⁻¹) * (u (a.1 • w)).1) i i = ((u w)⁻¹.1 * r g * (u w).1) i i := by
  have dg {b} {x y : Gal.Mat n O} (hx : x ∈ tri n O b) (hy : y ∈ tri n O b) : (x * y) i i = x i i * y i i :=
    Finset.sum_eq_single (s := .univ) (f := fun k => x i k * y k i) i (fun k _ ne => by
      obtain h | h : Out b i k ∨ Out b k i := by cases b <;> simp [Out, ne, ne.symm]
      · simp [hx _ _ h]
      · simp [hy _ _ h]) (by simp)
  have x := flag w hw a
  have y := flag w hw g
  have z := flag (a.1 • w) (Place.smul_mem_pPlaces.2 hw) a⁻¹
  rw [hg] at y
  rw [Subgroup.coe_inv, inv_smul_smul, F.prime_eq_iff.2 ⟨a, a.2, rfl⟩] at z
  have := dg (x := (u (a.1 • w))⁻¹.1 * r a * (u w).1 * ((u w)⁻¹.1 * r g * (u w).1)) (by
    simpa only [Subgroup.coe_mul, mul_smul, hg, map_mul, mul_assoc, Units.mul_inv_cancel_left] using flag w hw (a * g)) z
  rw [dg x y, mul_right_comm (G := O), ← dg x z] at this
  have e (m) : r a * (r a⁻¹ * m) = m := by rw [← mul_assoc, ← map_mul]; simp
  simpa only [map_mul, mul_assoc, Units.mul_inv_cancel_left, e, Units.inv_mul, Matrix.one_apply_eq, one_mul] using this

theorem Generic.entry [Nontrivial O] [Algebra ℤ_[p] O] {Pa : CyclicPatchedModules.Patched E W} {Th} (sees : Sees Pa Th) (le : F' ≤ F) {b} {S : F'.Lev}
    (deep : S.IsDeep) (large : S.Large) (G : Generic Th n b S) {r : MatRep F.G (Fin (n + 1)) O} {u c} (rd : Ready r u c)
    {R : Subalgebra ℤ_[p] (Y n b S)} {sp : R →ₐ[ℤ_[p]] O} (spec : IsSpec sp)
    (gen : ∀ g, ∃ y : R, y = (upt n b S).heckeGen g ∧ sp y = genAt r u le g) : Nonempty (Entry Pa le r u S) := by
  choose y ey sy using gen
  have rev {A : Type} [CommRing A] [Nontrivial A] (M : Gal.Mat n A) (i) : M.charpolyRev.coeff i = M.charpoly.coeff (Polynomial.revAt (n + 1) i) := by
    rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hk {w} (hw : w ∉ S) {g : F'.G} (hg : w.IsFrob F'.G g) (i) :
      G.φ (G.π (y (.coeff g (Polynomial.revAt (n + 1) i)))) = (Th.hecke G.x (F'.prime w)).coeff i := by
    rw [G.hecke w hw g hg, ← RingHom.coe_comp, GPt.mat_map, charpolyRev_map', Polynomial.coeff_map, rev, ey]; rfl
  have hk' {w : F'.Prime} (hw : w.place ∉ S) := hk hw (isFrob_frob w)
  simp only [Fld.prime_place] at hk'
  refine ⟨{
    Y := Y n b S, Z := G.Z, D := G.R, int := Y.exists_int, π := G.π, φ := G.φ, injective := G.injective, δ := G.δ, R, sp, spec
    θ := fun w i => y (.coeff (frob w) (Polynomial.revAt (n + 1) i))
    wild := fun w hw g hg i => ?_
    fixed := fun w h t f => (((deep w h).resolve_left t).1 f).elim
    deep := fun w h f => ?_
    hecke := fun w hw g hg i => ?_
    sees := ⟨S.Tor (n + 1), inferInstance, inferInstance, inferInstance, .id _, G.δ, inferInstance, Pt.pull_id _, fun t c _ ⟨X, N, nl⟩ => by
      obtain ⟨a, b, e⟩ := ResolutionSupport.null_iff_rankAt_zero.2 nl
      simpa only [Terms.eval, fun w : {w : F'.Prime // w.place ∉ S} => hk' w.2] using
      (sees deep large G.δ G.φ G.x G.eq G.on G.interior t c ⟨X, N, ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.hom_ext (LinearMap.ext e)⟩)⟩ }⟩
  · obtain ⟨a, v, e⟩ : ∃ (a : F'.G) (v : F'.Prime), v.place = a.1 • w := ⟨⟨_, F'.mover_mem w⟩, _, (F'.mover_smul w).symm⟩
    have hg : g.1 • w = w := hg
    have wv : Wild v := by rwa [Wild, e, Place.smul_mem_pPlaces]
    have m : a * g * a⁻¹ ∈ Dec v := show (a.1 * g * a.1⁻¹) • v.place = v.place by rw [e, mul_smul, inv_smul_smul, mul_smul, hg]
    refine ⟨y (.δ v wv i ⟨_, m⟩), ?_, ?_⟩
    · rw [ey, ← S.loc_smul a.2, ← e]; exact (G.wild v wv _ m i).symm
    · simp only [sy, genAt, e]; exact flag_diag_conj rd.flag hw (Fld.res le a) (Fld.res le g) hg i
  · have t : ¬ Wild w := fun h => f ⟨p, h⟩
    refine ⟨(deep _ (S.mem_primes.1 h)).resolve_left t, fun i j e => G.distinct w h t (Units.ext (by rw [G.eq]; exact e)),
      ∑ j : Fin (n + 1), .C (y (.η w j)) * (.X - 1) ^ j.1, fun i => ?_, fun i => ?_⟩
    · simp [sy, genAt]
    · rw [G.chart w h t]; simp [Polynomial.eval₂_finset_sum, Polynomial.eval₂_pow, ey, GPt.heckeGen]
  · rw [rev]
    exact (congrArg sp (Subtype.ext (G.injective ((hk' (by rwa [← S.mem_primes, S.prime_mem_primes]) i).trans (hk hw hg i).symm)))).trans (sy _)
end

theorem supported_of (H : ∀ (p : ℕ) [Fact p.Prime] (E : ImagQuad p), p ≠ 2 → ∃ (W : Type) (_ : CommRing W) (_ : IsCoef p W)
    (Pa : CyclicPatchedModules.Patched E W) (Th : Theory E W), Th.ComplexesTheorems ∧ Th.EisensteinDivisorTheorem ∧ Sees Pa Th ∧ Enters Pa) : Supported := by
  intro p _ E F n O _ _ _ _ _ _ r u c hn rd K _ F' A hK le cyc st base χ θ bel
  obtain ⟨W, _, _, Pa, Th, h1, h3, sees, ent⟩ := H p E F.odd
  obtain ⟨S₀, d₀, cl⟩ := exists_closure rd.isRep rd.triv rd.spans rd.wild u rd.flag
  obtain ⟨S, hS, deep, large, ⟨G⟩⟩ := exists_generic h1 h3 hn base (S₀ := S₀.above le) fun w hw =>
    (d₀ w hw).imp_right fun h => ⟨h.1, fun g hg => h.2 ⟨hg.1, le hg.2⟩⟩
  have hp : (p : Y n (.std F' A) S) ∈ maximalIdeal _ := fun h => IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self (p : W)) (by
    simpa using (IsUnit.of_map G.δ (p : S.𝔸 W (n + 1)) (by simpa using h.map G.π)).map (Iwasawa.aug W _))
  have fin {A : Type} [CommRing A] [IsLocalRing A] (hp : (p : A) ∈ maximalIdeal A) (int : ∀ y : A, ∃ a : ℤ, y - a ∈ maximalIdeal A) :
      Finite (ResidueField A) :=
    have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
    .of_surjective (ZMod.castHom (dvd_refl p) _) (residue_surjective.forall.2 fun y => (int y).elim fun a h =>
      ⟨a, (map_intCast _ a).trans (Ideal.Quotient.eq.2 h).symm⟩)
  have := fin hp Y.exists_int
  obtain ⟨R, sp, spec, gen⟩ := exists_isSpec (upt n (.std F' A) S).heckeGen (genAt r u le) hp
    fun j => (cl A F' le S st cyc hS j).imp fun m h f hf => by convert h f hf using 3; funext g; cases g <;> rfl
  obtain ⟨G⟩ := G.entry sees le deep large rd spec fun g => (gen g).elim fun _ h => ⟨_, rfl, h⟩
  refine ent G hK (fun P => Iff.trans ?_ ((bel.mem _).trans ((StageFunctoriality.place_mem_wild_iff (p := p) (K := K) (u := P)).trans StageFunctoriality.ofQ_wild.symm)).symm)
    ⟨fun v => (bel.mem v).2, bel.small, fun a h v m => bel.chr a h v ((bel.mem v).2 m), fun v h n => (n ((bel.mem v).1 h)).elim, bel.hecke⟩
  exact ⟨fun h => (deep _ h).resolve_right fun d => d.1 ⟨P.char, Cheb.char_eq_const.2 (.of_forall fun _ => rfl)⟩, fun h => S.isLevel.pPlaces_subset h⟩
end ArtinAllFields.Top
