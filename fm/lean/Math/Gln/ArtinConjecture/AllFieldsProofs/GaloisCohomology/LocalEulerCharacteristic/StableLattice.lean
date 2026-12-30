import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteExtensionCoefficients
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open ArtinGalois.TateEulerLimit

namespace ArtinGaloisProofs.LimitEulerDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Lat
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (T : Γ p → (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p]))

def orb : Submodule ℤ_[p] (ι → ℚ_[p]) :=
  Submodule.span ℤ_[p] {x | ∃ g ∈ H, ∃ b, x = T g (Pi.single b 1)}

theorem lat_coord (h1 : T 1 = LinearMap.id) (hm : ∀ a ∈ H, ∀ b ∈ H, T (a * b) = T a ∘ₗ T b)
    (hb : ∃ C : ℝ, ∀ g ∈ H, ∀ a b, ‖T g (Pi.single b 1) a‖ ≤ C) :
    ∃ (r : ℕ) (w : Module.Basis (Fin r) ℚ_[p] (ι → ℚ_[p])),
      ∀ g ∈ H, ∀ j, ∃ c : Fin r → ℤ_[p], T g (w j) = ∑ i, (c i : ℚ_[p]) • w i := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨C, hC⟩ := hb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C < (p : ℝ) ^ k := pow_unbounded_of_one_lt C hp1
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set q : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹ with hq
  have hq0 : q ≠ 0 := inv_ne_zero (pow_ne_zero _ hp0)
  let v : ι → (ι → ℚ_[p]) := fun a => q • Pi.single a 1
  have hvQ : LinearIndependent ℚ_[p] v := by
    have e : ⇑((Pi.basisFun ℚ_[p] ι).isUnitSMul (w := fun _ => q) (fun _ => hq0.isUnit)) = v := by
      funext a; simp [Module.Basis.isUnitSMul_apply, v]
    rw [← e]; exact Module.Basis.linearIndependent _
  have hvZ : LinearIndependent ℤ_[p] v := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).2 hvQ
  let bM : Module.Basis ι ℤ_[p] (Submodule.span ℤ_[p] (Set.range v)) := Module.Basis.span hvZ
  have hLM : orb H T ≤ Submodule.span ℤ_[p] (Set.range v) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨g, hg, b, rfl⟩
    set x := T g (Pi.single b 1) with hxdef
    have hx : x = ∑ a, ((p : ℚ_[p]) ^ k * x a) • v a := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
      rw [Finset.sum_eq_single c (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      simp only [if_true, mul_one]
      rw [hq, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
    rw [hx]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hint : ‖(p : ℚ_[p]) ^ k * x a‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p]
      have h1 := hC g hg a b
      have h2 : (0 : ℝ) < (p : ℝ)⁻¹ ^ k := by positivity
      calc (p : ℝ)⁻¹ ^ k * ‖x a‖ ≤ (p : ℝ)⁻¹ ^ k * (p : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (h1.trans hk.le) h2.le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    let z : ℤ_[p] := ⟨_, hint⟩
    have e : ((p : ℚ_[p]) ^ k * x a) • v a = z • v a := (algebraMap_smul ℚ_[p] z (v a)).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨r, bL⟩ := Submodule.basisOfPidOfLE hLM bM
  let w' : Fin r → (ι → ℚ_[p]) := fun i => (bL i : ι → ℚ_[p])
  have hliZ : LinearIndependent ℤ_[p] w' :=
    bL.linearIndependent.map' (orb H T).subtype (Submodule.ker_subtype _)
  have hliQ : LinearIndependent ℚ_[p] w' := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 hliZ
  have hspZ : Submodule.span ℤ_[p] (Set.range w') = orb H T := by
    have e : Set.range w' = (orb H T).subtype '' Set.range bL := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, bL.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range w') := by
    have he : ∀ b, (Pi.single b 1 : ι → ℚ_[p]) ∈ Submodule.span ℚ_[p] (Set.range w') := by
      intro b
      have h1' : (Pi.single b 1 : ι → ℚ_[p]) ∈ orb H T :=
        Submodule.subset_span ⟨1, H.one_mem, b, by rw [h1]; rfl⟩
      rw [← hspZ] at h1'
      exact Submodule.span_le_restrictScalars ℤ_[p] ℚ_[p] _ h1'
    rw [← (Pi.basisFun ℚ_[p] ι).span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    simpa using he b
  refine ⟨r, Module.Basis.mk hliQ hsp, fun g hg j => ?_⟩
  have hstab : orb H T ≤ (orb H T).comap ((T g).restrictScalars ℤ_[p]) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨g', hg', b, rfl⟩
    show T g (T g' (Pi.single b 1)) ∈ orb H T
    exact Submodule.subset_span ⟨g * g', H.mul_mem hg hg', b, by rw [hm g hg g' hg']; rfl⟩
  have hmem : T g (w' j) ∈ orb H T := hstab (bL j).2
  refine ⟨fun i => bL.repr ⟨_, hmem⟩ i, ?_⟩
  simp only [Module.Basis.mk_apply]
  show ((⟨T g (w' j), hmem⟩ : orb H T) : ι → ℚ_[p]) = _
  conv_lhs => rw [← bL.sum_repr ⟨T g (w' j), hmem⟩]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, ← algebraMap_smul ℚ_[p]]
  rfl
end Lat

section Crd
variable {E : IntermediateField ℚ_[p] (Qp p)} {V : Type} [AddCommGroup V] [Module E V] {e n : ℕ}
  (bE : Module.Basis (Fin e) ℚ_[p] E) (bV : Module.Basis (Fin n) E V)

def padicCoordinates (v : V) : Fin e × Fin n → ℚ_[p] := fun a => bE.repr (bV.repr v a.2) a.1

def emb : (Fin e × Fin n → ℚ_[p]) →+ V where
  toFun x := ∑ j, (∑ i, x (i, j) • bE i) • bV j
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

theorem emb_smul (c : ℚ_[p]) (x : Fin e × Fin n → ℚ_[p]) :
    emb bE bV (c • x) = algebraMap ℚ_[p] E c • emb bE bV x := by
  simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum, Pi.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← Algebra.smul_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_smul]

theorem latticeCoord_embed (x : Fin e × Fin n → ℚ_[p]) : padicCoordinates bE bV (emb bE bV x) = x := by
  funext a
  simp only [padicCoordinates, emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a.2 (fun b _ hb => by simp [hb]) (by simp), if_pos rfl]
  simp [Finsupp.single_apply]

theorem emb_coordinates_eq_self (v : V) : emb bE bV (padicCoordinates bE bV v) = v := by
  simp only [padicCoordinates, emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Module.Basis.sum_repr]

theorem latticeCoord_add (u v : V) : padicCoordinates bE bV (u + v) = padicCoordinates bE bV u + padicCoordinates bE bV v := by
  funext a; simp [padicCoordinates]

theorem latticeCoord_algebraMap_smul (c : ℚ_[p]) (v : V) : padicCoordinates bE bV (algebraMap ℚ_[p] E c • v) = c • padicCoordinates bE bV v := by
  funext a
  simp only [padicCoordinates, map_smul, Finsupp.smul_apply, Pi.smul_apply]
  rw [smul_eq_mul, ← Algebra.smul_def, map_smul, Finsupp.smul_apply]
end Crd

theorem stableLatticeExists_holds₂ : StableLatticeExists₃ p := by
  intro E H V _ _ _ ρ fdE hH hρ
  classical
  have := fdE
  let bE := Module.finBasis ℚ_[p] E
  let bV := Module.finBasis E V
  let T : Γ p → (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V) → ℚ_[p]) →ₗ[ℚ_[p]]
      (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V) → ℚ_[p]) := fun g =>
    { toFun := fun x => padicCoordinates bE bV (ρ g (emb bE bV x))
      map_add' := fun x y => by simp only [map_add, latticeCoord_add]
      map_smul' := fun c x => by simp only [emb_smul, map_smul, latticeCoord_algebraMap_smul, RingHom.id_apply] }
  have hTapp : ∀ g x, T g x = padicCoordinates bE bV (ρ g (emb bE bV x)) := fun _ _ => rfl
  have h1 : T 1 = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    rw [hTapp, hρ.1, Module.End.one_apply, latticeCoord_embed]
    rfl
  have hm : ∀ a ∈ H, ∀ b ∈ H, T (a * b) = T a ∘ₗ T b := by
    intro a ha b hb
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, hTapp, hTapp, hTapp, emb_coordinates_eq_self, hρ.2.1 a ha b hb, Module.End.mul_apply]
  have hb : ∃ C : ℝ, ∀ g ∈ H, ∀ a b, ‖T g (Pi.single b 1) a‖ ≤ C := by
    have hK : IsCompact (H : Set (Γ p)) := (H.isClosed_of_isOpen hH).isCompact
    have hc : ContinuousOn (fun g => fun ab : (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V)) ×
        (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V)) => T g (Pi.single ab.2 1) ab.1) H := by
      refine continuousOn_pi.2 fun ab => ?_
      have hcoord : Continuous (bE.coord ab.1.1) := LinearMap.continuous_of_finiteDimensional _
      exact (hcoord.comp_continuousOn (hρ.2.2 (bV.coord ab.1.2) (emb bE bV (Pi.single ab.2 1)))).congr
        fun g _ => rfl
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨C, fun g hg a b => (norm_le_pi_norm (fun ab : (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V)) ×
        (Fin (Module.finrank ℚ_[p] E) × Fin (Module.finrank E V)) => T g (Pi.single ab.2 1) ab.1) (a, b)).trans
          (hC g hg)⟩
  obtain ⟨r, w, hw⟩ := lat_coord H T h1 hm hb
  refine ⟨r, fun i => emb bE bV (w i), ?_, fun g hg j => ?_⟩
  · have e : (fun a : Fin r → ℚ_[p] => ∑ i, algebraMap ℚ_[p] E (a i) • emb bE bV (w i)) =
        emb bE bV ∘ w.equivFun.symm := by
      funext a
      simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum, emb_smul]
    rw [e]
    refine Function.Bijective.comp ⟨fun x y hxy => ?_, fun v => ⟨padicCoordinates bE bV v, emb_coordinates_eq_self bE bV v⟩⟩
      w.equivFun.symm.bijective
    rw [← latticeCoord_embed bE bV x, ← latticeCoord_embed bE bV y, hxy]
  · obtain ⟨c, hc⟩ := hw g hg j
    refine ⟨c, ?_⟩
    rw [← emb_coordinates_eq_self bE bV (ρ g (emb bE bV (w j))), ← hTapp, hc, map_sum]
    simp only [emb_smul]

end
end ArtinGaloisProofs.LimitEulerDescent
