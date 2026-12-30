import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Action
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.LimitOfMeasures
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Representation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Representations
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Number
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W R O O' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [CommRing R] [IsCNL R] [CommRing O] [IsCNL O] [CommRing O'] [IsCNL O'] {S T : F.Lev} {Q : ℕ → F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
  {𝔷 : OperatorMeasure 𝔫}
variable {B : L.Base p} [B.Over F.G] {𝔤 : Ground B F} [PComplete p R] [IsDomain R] [Algebra (OO W) R] [Ints p W] [Fits p W] {A : Type} [CommRing A] [IsCNL A]
  [Algebra ℤ_[p] A] {P : Rep p n A} {φ : A →+* R} [IsLocalHom φ]

variable (𝔷 𝔤 n) in
def HasEigs (du : Bool := false) : Prop := ∀ (A O : Type) [CommRing A] [IsCNL A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] [CommRing O] [IsCNL O] [PComplete p O]
  [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [Fits p O] (f : A →+* O) (Q : F.Lev) (P : Rep p n A) (δ : _ → Q.H →* Oˣ), IsTuple Q P → Numbers δ (P.map f) →
  (∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) →
  (∀ w ∈ tames Q, ∀ i k, i ≠ k → ∃ g : F.G, ↑g ∈ w.D ∧ (δ i (Q.loc w g)).1 ≠ algebraMap ℤ_[p] O (F.ε g) * δ k (Q.loc w g)) →
  ∃ θ, 𝔷.IsEig δ ((P.map f).rep F) θ ∧ (SelmerMod B 𝔤.t Ints.unr 𝔤.X (𝔤.X ⊔ Q) (((cond du P.dual P).map f).rep F) θ (maximalIdeal O) →
    𝔤.IsEigen (𝔤.X ⊔ Q) (((cond du P.dual P).map f).rep F) θ)

theorem interpolates [IsDomain A] (hX : 𝔷.X = 𝔤.X) (pu : Pushes n 𝔷) {du} (ei : HasEigs n 𝔷 𝔤 du) (rs : Residual 𝔣 θ 𝔷 𝔤) {Θ} (sys : 𝔷.IsSys 𝔣 θ Θ) (fam : IsFamily S P)
    (res : ∀ r : R, ∃ c : OO W, r - algebraMap _ R c ∈ maximalIdeal R) (rad : ((maximalIdeal A).map φ).radical = maximalIdeal R) (dim : ringKrullDim R = ringKrullDim A)
    (η : TamePrime F → Fin (n + 1) → A) (sm : ∀ v i, η v i ∈ maximalIdeal A)
    (chart : ∀ v : TamePrime F, v.1 ∈ S.primes → P.rep F (Gal.tau v.1) = 1 + Polynomial.aeval (P.rep F (frob v.1) - 1) (poly (η v)) ∧
      ((P.rep F (frob v.1)).charpoly.map (algebraMap A (FractionRing A))).Separable)
    {g : 𝕋 (OO W) F n →+* R} (hg : g = (Dat.map φ { P.dat F with η }).hom (OO W)) (a : Simple 𝔣 𝔫 (RingHom.ker g)) (v : IsVal 𝔣 𝔫 g ⊥ (.id R) θ)
    (cen : ∀ c, 𝔷.IsSeq S c → Central 𝔫 (𝔷.seq 𝔣 c)) (bd : IsLocalHom g → Bounded 𝔣 θ 𝔷) : 𝔤.Interpolates ((MC.const W R).comp Ints.unr) S (cond du P.dual P) φ Θ := by
  intro r r0
  have rep := fam.toIsRep
  have := local_alg p W R
  obtain ⟨c, c0, acts⟩ := exists_acts a v
  choose Δ Δ0 hΔ using fun v : Sh.Tame S => exists_disc (n := n + 1) (chart ⟨v.1.1, v.2⟩ v.1.2).2
  choose O₀ i1 i2 i3 i4 i5 z lz z0 Q Z ap using fun r : {r : A // r ≠ 0} => fam.dense (r * ∏ v, Δ v) (mul_ne_zero r.2 (Finset.prod_ne_zero_iff.2 fun v _ => Δ0 v))
  simp only [map_mul, _root_.map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at z0
  have fin (b) : Module.Finite ℤ_[p] (O₀ b) := (ap b).tuple.exists.elim fun _ h => h.finite
  have mo := Polynomial.monic_prod_of_monic .univ _ fun (v : Sh.Tame S) _ => (P.rep F (frob v.1.1)).charpoly_monic
  obtain ⟨b, O, O', _, _, _, _, _, _, _, f, i, u, y, _, _, _, _, he, sp, inj, y0, yφ, yC⟩ := Interpolation₂.exists_point (W := W) φ z fam.res res rad dim
    (fun b => (ap b).tuple.exists.elim fun _ h => nonZeroDivisors.ne_zero h.flat) (fun x h => ⟨_, (z0 ⟨x, h⟩).1⟩) mo (mul_ne_zero r0 c0)
  rw [y.map_mul, mul_ne_zero_iff] at y0
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O
  let := (padicIntHom p O).toAlgebra
  let := (f.comp (algebraMap (Witt p) W)).toAlgebra
  have : Fits p O := ⟨fun w => (Ints.e_map he _).trans (Fits.e_witt w)⟩
  have : IsLocalHom (z b).toRingHom := ⟨(lz b).1⟩
  let j := i.comp (z b).toRingHom
  replace ap := ap b
  choose α hα using fun v : Sh.Tame S => exists_roots (n := n + 1) ((P.rep F (frob v.1.1)).charpoly_monic.map j)
    (sp.of_dvd (mo.map _).ne_zero (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)))) (by rw [(Matrix.charpoly_monic _).natDegree_map]; simp)
  have := Ints.charZero p O
  have ii := Interpolation₂.PointDensity.injective_of_dvr_of_natCast_ne_zero (p := p) (fun h => Ints.p_mem p O (map_natCast i p ▸ h.map i)) (NeZero.ne (p : O)) i
  have iα (v) := hΔ v O j _ (hα v) ((map_ne_zero_iff i ii).2 ((z0 b).2 v (Finset.mem_univ _)))
  simp only [← Matrix.charpoly_map, ← rep_map rep] at hα
  obtain ⟨δ, δ', small, wild, hφ, hτ, nb, chr⟩ := exists_numbers 𝔫 ap (rep.map (z b).toRingHom) a.deep i α iα hα
  obtain ⟨θ', hθ⟩ := ((ap.tuple.and nb).mono fun m h => ei _ O i _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).choice
  let d : Dat F n A := { P.dat F with η }
  have co {C : Type} [CommRing C] (q : A →+* C) (k) : (d.map q).co k = q (d.co k) := by
    rcases k with (_ | _) | _ | _ <;> first | rfl | exact ((q.map_sub _ 1).trans (congrArg _ q.map_one)).symm
  have mem (k) : (d.map j).co k ∈ maximalIdeal O := by
    rcases k with (_ | ⟨v, g, k⟩) | ⟨v, k⟩ | ⟨v, k⟩
    · exact map_nonunit j 0 (zero_mem _)
    · have := small k (S.loc v.1.place g.1); rwa [wild _ v.2 g.1.1 ⟨g.2, g.1.2⟩] at this
    · exact map_nonunit j _ (sm v k)
    · have := coeff_mem (small_sup rep j 𝔤.tame) (frob v.1) k; rwa [← dat_a rep] at this
  have cl : IsClassical S (Q b) 𝔷 (d.map j) ((P.map j).rep F) δ (fun m => (((Z b m).map (z b)).map i).rep F) δ' θ' :=
    ⟨ap.stages, mem, fun v => funext (dat_a rep j v), small, fun v g => wild _ v.2 _ ⟨g.2, g.1.2⟩, by simpa only [hφ] using iα, by simpa only [hφ] using hα,
      fun v k => (hτ v k _ (chart_map rep j (chart ⟨v.1.1, v.2⟩ v.1.2).1)).trans (by simp [hφ, d]; rfl), chr,
      fun v fx => hecke_lim (rep.map (z b).toRingHom) i 𝔤.field 𝔤.tame 𝔤.fixed ap fx (Gal.frob_mem v), hθ.mono fun _ h => h.1⟩
  replace mem (k) : (d.map φ).co k ∈ maximalIdeal R := co φ k ▸ map_nonunit φ _ fun h => mem k (co j k ▸ h.map j)
  have gX (k) : (d.map φ).hom (OO W) (Ser.X _ k) = (d.map φ).co k := Ser.ev_X mem k
  replace bd := bd (hg ▸ ⟨((Ser.isLocalHom_iff ((d.map φ).hom (OO W))).2 fun k => gX k ▸ mem k).1⟩)
  have key (c : ℕ → ThetaCoefficientIndex F) (md : ∀ᶠ m in NatHyperfilter, MC.Mod (𝔷.X ⊔ Q b m) (c m).S) : y (θ (𝔷.seq 𝔣 c)) = u.comp (ultraRingToCompletion O) (UltraRing.mk fun m => (c m).of (θ' m)) :=
    have ie := IsFractionRing.injective O' (FractionRing O')
    have k := cen c (isSeq ap.stages md)
    ie (cl.limit f u (g := y.comp g) (fun c => by rw [← yC, hg]; exact congrArg y (AlgHom.commutes _ _))
      (fun k => by rw [hg, co]; exact (congrArg y ((gX k).trans (co φ k))).trans (yφ _)) a.deep pu inj (fun _ => rfl)
      (fun _ m => (congrArg y (a.rel m)).trans y.map_zero) md k ie (acts _ ((algebraMap O' (FractionRing O')).comp y) ((map_ne_zero_iff _ ie).2 y0.2) _ k))
  choose! Θ' lim eq using bd.limit (hX ▸ 𝔤.fixed) ap.stages sys y (u.comp (ultraRingToCompletion O)) (inj.comp (FaithfulSMul.algebraMap_injective _ (UltraRing (UltraRing O)))) key
  rw [hX] at lim eq
  have dm (P : Rep p n A) : (cond du P.dual P).map (z b) = cond du (P.map (z b)).dual (P.map (z b)) := by cases du; exacts [rfl, P.dual_map (z b).toRingHom]
  refine ⟨O₀ b, O, O', _, i2 b, i3 b, i4 b, _, _, ‹_›, ‹_›, ‹_›, _, ‹_›, z b, i, u.comp (ultraRingToCompletion O), y, lz b, inferInstance, inferInstance, inferInstance, y0.1, yφ,
    fun w => by rw [← Ints.comp_unr he]; exact yC fun _ => Ints.unr w, Q b, fun m => cond du (Z b m).dual (Z b m), Θ',
    by simp only [dm]; cases du; exacts [ap, ap.dual], ⟨θ', ?_, lim⟩, eq⟩
  filter_upwards [hθ, ap.tuple, rs.selmerMod hX ap.stages y _ f (fun c => yC fun i => c i.2) key] with m h t k
  rw [Ints.comp_unr he] at k
  rw [dm]
  exact h.2 (k _ (small_sup (by cases du; exacts [t.1, t.dual.1]) i 𝔤.tame))

end ArtinAllFields.EF.MC.Interpolation₂
