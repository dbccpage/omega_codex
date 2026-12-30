import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.UnitScalar
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂ twist
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {Λ R C A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {𝔏 : Locals p} {ι : Λ →+* A} {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {S₀ T : Set (Place p)} [Fact (IsLevel L.toSubgroup T)]

namespace BoundaryHolomorphy
variable (B L S)

theorem locs_unit_mem_and_eq_plog (v : B.PrimesAboveP L) (u : v.Kˣ) (h : ‖(u : v.K)‖ = 1) : localToClassGroup B L S v u ∈ (edge B L S).D ∧
    ((edge B L S).ℓ (localToClassGroup B L S v u)).toAdd = B.sign v.emb • P.padicLogarithm (Algebra.norm ℚ_[p] (u : v.K)) := by
  have m : (B.loc L v.emb (art _ u)).1 ∈ (B.place v.emb).I := B.dec_mem_I.2 (hasDeg_artinMap (by rw [h, one_pow, pow_zero]))
  have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
  rw [B.edge_D, B.edge_ℓ, B.comp_apply, Base.HasEll.ellOn_apply, toAdd_ofAdd, B.ell_inertia m, B.coe_loc, B.eps_dec, cyclotomicCharacter_artinMap, this]
  exact ⟨Subgroup.mem_iSup_of_mem (B.place v.emb) (Subgroup.mem_iSup_of_mem (B.place_mem _) ⟨_, m, rfl⟩), by simp [Units.smul_def]⟩

theorem isLocal (v : B.PrimesAboveP L) : Blk.IsLocal (edge B L S) (localToClassGroup B L S v) := ⟨B.sign v.emb, fun u h => locs_unit_mem_and_eq_plog B L S v u (Pow.norm_of_sub_one h)⟩

theorem D_le {H : Subgroup (Cl L.toSubgroup S)} (h : ∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖(u : v.K)‖ = 1 → localToClassGroup B L S v u ∈ H) : (edge B L S).D ≤ H := by
  refine iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨v, g, hg, rfl⟩ := (B.isReps L).surj w hw
  have hx := Place.mem_I_smul.1 hx
  obtain ⟨s, hs⟩ := B.mem_D.1 (Place.I_le_D _ hx)
  lift g to L.toSubgroup using hg
  obtain ⟨s, e, d⟩ : ∃ s, B.loc L v.emb s = g⁻¹ * x * g ∧ HasDeg s.1 0 :=
    ⟨⟨s, by rw [B.fixingSubgroup_fld]; exact show B.dec _ s ∈ L.toSubgroup from hs ▸ (g⁻¹ * x * g).2⟩, Subtype.ext hs, B.dec_mem_I.1 (hs ▸ hx)⟩
  obtain ⟨u, n, a⟩ := exists_artin_eq d
  let φ := (toCl _ S).comp (B.loc L v.emb)
  have : φ ((art _ u)⁻¹ * s) = 1 := Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker φ.toMonoidHom)
    (isClosed_eq φ.continuous continuous_const) (QuotientGroup.eq.1 ((mk_art_eq_artin _ u).trans a))
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  have k := h v u ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 (n.trans (pow_zero _)))
  rw [show localToClassGroup B L S v u = toCl _ S (B.loc L v.emb s) from this] at k
  simpa [e] using k

variable {B L S}

theorem map_toCl (le : S ⊆ T) (g : L.toSubgroup) : Cl.map le_rfl le (toCl _ T g) = toCl _ S g := by
  rw [← cl_coe, ← cl_coe]; exact Cl.map_cl _ _ g.2

theorem map_localToClassGroup (le : S ⊆ T) (v u) : Cl.map le_rfl le (localToClassGroup B L T v u) = localToClassGroup B L S v u := by rw [B.comp_apply, B.comp_apply, map_toCl]

theorem comp_map_comp_locs (le : S ⊆ T) {H : Type} [Monoid H] [TopologicalSpace H] (χ : Cl L.toSubgroup S →ₜ* H) (v) :
    (χ.comp (Cl.map le_rfl le)).comp (localToClassGroup B L T v) = χ.comp (localToClassGroup B L S v) := ContinuousMonoidHom.ext fun u => congrArg χ (map_localToClassGroup le v u)

theorem far_map (le : S ⊆ T) (ζ : Roots p ℂ_[p]) (P : ℕ → Chars (Cl L.toSubgroup T) ℂ_[p] → Prop)
    (h : (edge B L T).Far fun n δ => P n ((edge B L T).θ ζ n * δ)) :
    (edge B L S).Far fun n δ => P n (((edge B L S).θ ζ n * δ).comp (Cl.map le_rfl le)) := by
  simpa only [one_mul] using Edge.Far.affine_θ h 1 (isHom_map B le_rfl le).mem fun d _ => by
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ d
    rw [map_toCl, B.edge_ℓ, B.edge_ℓ]
    simp only [Base.HasEll.ellOn_apply]

end BoundaryHolomorphy

theorem Wide.mono (h : Wide B S₀ ν S) (le : S ⊆ T) : Wide B S₀ ν T := by
  obtain ⟨l, ne, e⟩ := h.tame
  exact ⟨h.sub.trans le, fun w hw => h.unr w (mt (@le w) hw), fun l => let ⟨l, e⟩ := h.full l;
    ⟨l.comp (Cl.map le_rfl le), fun v u => (congrArg l (BoundaryHolomorphy.map_localToClassGroup le v u)).trans (e v u)⟩,
    l.comp (Cl.map le_rfl le), fun z => ne (ContinuousMonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := Cl.map_surjective L.toSubgroup le x
      exact congrArg (· y) z),
    fun v u => (congrArg l (BoundaryHolomorphy.map_localToClassGroup le v u)).trans (e v u)⟩

namespace Multivector
variable (Z : Multivector C V 𝔏 X ν ι η) (hS : Wide B X.S₀ ν S)
include hS

theorem boundary (prim : ∀ t, (V.Θ X ν S t).Primitive) : ∃ s : Bool → (∀ v : B.PrimesAboveP L, Chars v.Kˣ C) → A,
    (∀ t δ δ', (∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖(u : v.K)‖ = 1 → δ v u = δ' v u) → s t δ = s t δ') ∧
    ∀ T [Fact (IsLevel L.toSubgroup T)], T ⊆ S → Wide B X.S₀ ν T → (∀ t, NearHol (edge B L T) fun χ => s t fun v => χ.comp (localToClassGroup B L T v)) ∧
      ∀ᶠ χ in (edge B L T).near C, ∏ t, s t (fun v => χ.comp (localToClassGroup B L T v)) = algebraMap C A (∏ v, W.P p (χ.comp (localToClassGroup B L T v))) ∧
        ∀ t, Z.z T χ _ (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) t (blk (base W ν η) (localToClassGroup B L T) χ)) =
          s t (fun v => χ.comp (localToClassGroup B L T v)) * (χ (toCl _ T (cond t 1 Z.y)) : C) • (edge B L T).val ι (V.Θ X ν T t) χ := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have hol := fun T [Fact (IsLevel L.toSubgroup T)] w => BoundaryHolomorphy.holNear_hPos B.odd (Z.analytic T w) (BoundaryHolomorphy.isLocal B L T) fun v => 𝔏.Bd v.K
  choose s hs sees val using fun t => BoundaryHolomorphy.exists_scalar Z.point ((Z.hasΘ S hS).2 t) (prim t) hS.full (BoundaryHolomorphy.isLocal B L S)
    (((Chars.Hol.apply (toCl _ S (cond t 1 Z.y))⁻¹).holNear _).smul (hol S hS t)) W.top V.z (fun n χ => Z.s t n fun v => χ.comp (localToClassGroup B L S v))
    (fun n => Chars.seesOnly_iff.2 fun _ _ e => Z.s_congr _ _ _ _ fun v u h => e _ (BoundaryHolomorphy.locs_unit_mem_and_eq_plog B L S v u h).1)
    (BoundaryHolomorphy.far_imp (Z.val S hS) (Z.val S hS) fun n δ a _ high => by
      rw [(a V.z _ rfl high).2 t, mul_smul_comm, smul_smul, map_inv, Units.inv_mul, one_smul])
  obtain ⟨pick, congr, e⟩ : ∃ pick : (∀ v : B.PrimesAboveP L, Chars v.Kˣ C) → Chars (Cl L.toSubgroup S) C,
      (∀ δ δ', (∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖(u : v.K)‖ = 1 → δ v u = δ' v u) → pick δ = pick δ') ∧
      ∀ t χ, s t χ = s t (pick fun v => χ.comp (localToClassGroup B L S v)) := by
    let r (δ : ∀ v : B.PrimesAboveP L, Chars v.Kˣ C) (v : B.PrimesAboveP L) (u : {u : v.Kˣ // ‖(u : v.K)‖ = 1}) := δ v u
    let f (χ : Chars (Cl L.toSubgroup S) C) := r fun v => χ.comp (localToClassGroup B L S v)
    exact ⟨fun δ => f.invFun (r δ), fun _ _ h => congrArg _ (funext₂ fun v u => h v u u.2), fun t χ => Chars.seesOnly_iff.1 (sees t) _ _
      (BoundaryHolomorphy.D_le B L S (H := χ.toMonoidHom.eqLocus (f.invFun (f χ)).toMonoidHom) fun v u h => (congrFun₂ (f.invFun_eq ⟨χ, rfl⟩) v ⟨u, h⟩).symm)⟩
  refine ⟨fun t δ => s t (pick δ), fun t _ _ h => congrArg _ (congr _ _ h), fun T _ le hT => ?_⟩
  replace e : ∀ t (χ : Chars (Cl L.toSubgroup T) C), s t (χ.comp (Cl.map le_rfl le)) = s t (pick fun v => χ.comp (localToClassGroup B L T v)) := fun t _ =>
    (e t _).trans (by simp only [BoundaryHolomorphy.comp_map_comp_locs le])
  replace hs := fun t => (hs t).comp (isHom_map B le_rfl le)
  replace val : (edge B L T).Far fun n δ => ∀ t, (∀ v, High W.top (((edge B L T).θ V.z n * δ).comp (localToClassGroup B L T v))) →
      s t ((up C ((edge B L T).θ V.z n * δ)).comp (Cl.map le_rfl le)) = Z.s t n fun v => ((edge B L T).θ V.z n * δ).comp (localToClassGroup B L T v) :=
    .all fun t => by
      simpa only [BoundaryHolomorphy.comp_map_comp_locs le, BoundaryHolomorphy.up_comp] using BoundaryHolomorphy.far_map le V.z (fun n χ => (∀ v, High W.top (χ.comp (localToClassGroup B L S v))) → s t (up C χ) = Z.s t n fun v => χ.comp (localToClassGroup B L S v)) (val t)
  simp only [← e]
  refine ⟨fun t => BoundaryHolomorphy.nearHol (hs t), .and ?_ (eventually_all.2 fun t => ?_)⟩
  · refine BoundaryHolomorphy.eq_of_far (.prod _ fun t _ => hs t) (.map (algebraMapCLM C A) (.prod _ fun v _ => Chars.Hol.holNear _
      (by simpa only [one_mul] using (W.hol_P (p := p) (C := C)).affine 1 (localToClassGroup B L T v)))) hT.full W.top V.z (BoundaryHolomorphy.far_imp val (Z.val T hT) fun n δ a b high => ?_)
    simp only [a _ high]
    rw [(b V.z _ rfl high).1, BoundaryHolomorphy.cp_eq_algebraMap C, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun v _ => BoundaryHolomorphy.map_P W _)
  refine BoundaryHolomorphy.eq_of_far (hol T hT t) ((hs t).mul (((Chars.Hol.apply _).holNear _).smul ((edge B L T).overFun_val Z.point ((Z.hasΘ T hT).2 t)).1))
    hT.full W.top V.z (BoundaryHolomorphy.far_imp val (Z.val T hT) fun n δ a b high => ?_)
  rw [a t high]; exact (b V.z _ rfl high).2 t

theorem norm (le : S ⊆ T) {f : Chars (Cl L.toSubgroup S) C → A} (hf : Chars.Hol f)
    (h : ∀ᶠ χ in (edge B L S).near C,
      (edge B L T).val ι (V.Θ X ν T true) (χ.comp (Cl.map le_rfl le)) = f χ * (edge B L S).val ι (V.Θ X ν S true) χ)
    (χ : Chars (Cl L.toSubgroup S) C) {δ} (hδ : δ = blk (base W ν η) (localToClassGroup B L S) χ) (off : ∀ v i, Blk.Off (δ v i)) :
    Z.z T (χ.comp (Cl.map le_rfl le)) δ = f χ • Z.z S χ δ := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  subst hδ
  have hT := hS.mono le
  have hol := fun T [Fact (IsLevel L.toSubgroup T)] w => BoundaryHolomorphy.holNear_hPos B.odd (Z.analytic T w) (BoundaryHolomorphy.isLocal B L T) (fun v => 𝔏.Bd v.K) true
  let P T [Fact (IsLevel L.toSubgroup T)] n (χ : Chars (Cl L.toSubgroup T) ℂ_[p]) := (∀ v, High W.top (χ.comp (localToClassGroup B L T v))) →
    Z.z T (up C χ) _ (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) true (blk (base W ν η) (localToClassGroup B L T) (up C χ))) =
      Z.s true n (fun v => χ.comp (localToClassGroup B L T v)) * (edge B L T).val ι (V.Θ X ν T true) (up C χ)
  have val : ∀ T [Fact (IsLevel L.toSubgroup T)], Wide B X.S₀ ν T → (edge B L T).Far fun n δ => P T n ((edge B L T).θ V.z n * δ) := fun T _ w =>
    BoundaryHolomorphy.far_imp (Z.val T w) (Z.val T w) fun n δ a _ high => by rw [(a V.z _ rfl high).2, cond_true, map_one, map_one, Units.val_one, one_smul]
  refine BoundaryHolomorphy.eq_of_hPos B.odd (fun v => 𝔏.Bd v.K) (Z.analytic S hS) (Z.analytic T hT) (Cl.map le_rfl le) (BoundaryHolomorphy.map_localToClassGroup le) hS.full (BoundaryHolomorphy.isLocal B L S) hf
    (t := true) ?_ χ ⟨fun v σ => ?_, fun v i j ne => (Z.distinct v ne).imp fun u h => ?_⟩ off
  · refine (BoundaryHolomorphy.nearHol (((hol T hT).comp (isHom_map B le_rfl le)).sub ((hf.holNear _).mul (hol S hS)))).eq_zero hS.full W.top V.z
      (BoundaryHolomorphy.far_imp (BoundaryHolomorphy.far_imp (BoundaryHolomorphy.far_map le V.z (P T) (val T hT)) (val S hS) fun _ _ => And.intro)
        ((edge B L S).far_of_near V.z (((edge B L S).tendsto_map (algebraMap ℂ_[p] C) (norm_algebraMap' C)).eventually h)) fun n δ => ?_)
    generalize (edge B L S).θ V.z n * δ = ψ
    intro a e high
    rw [sub_eq_zero, a.2 high, mul_left_comm, ← e]
    have a := a.1 (by simpa only [BoundaryHolomorphy.comp_map_comp_locs le] using high)
    rw [BoundaryHolomorphy.up_comp] at a
    simpa only [BoundaryHolomorphy.comp_map_comp_locs le] using a
  · exact (BoundaryHolomorphy.exists_wt (B.comp v.emb ν) W.top (χ.comp (localToClassGroup B L S v)) σ).imp fun _ h i => h _ (Z.smooth v i)
  · simpa only [blk, Blk.twist, base, ContinuousMonoidHom.mul_apply, Units.val_mul, ← sub_mul, Units.isUnit_mul_units] using h

end Multivector
end ArtinSoluble.L.Multivectors
