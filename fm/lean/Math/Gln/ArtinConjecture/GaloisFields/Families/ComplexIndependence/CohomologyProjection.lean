import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.ElementHomotopy
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap cyclesMap)
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {P Q X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem exists_cycle (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) (x : X.X i) (h : dd X i (i + 1) x = 0) :
    ∃ c : X.cycles i, (X.iCycles i).hom c = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk _ _ (X.iCycles_d i (i + 1))).exact_of_f_is_kernel (X.cyclesIsKernel i (i + 1) (by simp))) x h

theorem iCycles_inj (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) : Function.Injective (X.iCycles i).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem iCycles_cyc (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) (c : X.cycles i) :
    dd X i (i + 1) ((X.iCycles i).hom c) = 0 :=
  congrArg (fun u => u.hom c) (X.iCycles_d i (i + 1))

theorem class_surj (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) : Function.Surjective (X.homologyπ i).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem class_zero (X : CochainComplex (ModuleCat.{0} R) ℕ) (i : ℕ) (c : X.cycles i) :
    (X.homologyπ i).hom c = 0 ↔ ∃ y, dd X (i - 1) i y = (X.iCycles i).hom c := by
  have hp : (ComplexShape.up ℕ).prev i = i - 1 := by cases i <;> simp
  have ex := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.mk _ _
    (X.toCycles_comp_homologyπ (i - 1) i)).exact_of_g_is_cokernel (X.homologyIsCokernel (i - 1) i hp))
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := ex c h
    exact ⟨y, (congrArg (fun u => u.hom y) (X.toCycles_i (i - 1) i)).symm⟩
  · rintro ⟨y, hy⟩
    have : c = (X.toCycles (i - 1) i).hom y :=
      iCycles_inj X i (hy.symm.trans (congrArg (fun u => u.hom y) (X.toCycles_i (i - 1) i)).symm)
    rw [this]
    exact congrArg (fun u => u.hom y) (X.toCycles_comp_homologyπ (i - 1) i)

theorem class_map (φ : P ⟶ Q) (i : ℕ) (c : P.cycles i) :
    (homologyMap φ i).hom ((P.homologyπ i).hom c) = (Q.homologyπ i).hom ((cyclesMap φ i).hom c) ∧
      (Q.iCycles i).hom ((cyclesMap φ i).hom c) = ev φ i ((P.iCycles i).hom c) :=
  ⟨congrArg (fun u => u.hom c) (HomologicalComplex.homologyπ_naturality φ i),
    congrArg (fun u => u.hom c) (HomologicalComplex.cyclesMap_i φ i)⟩

theorem injectiveOnCohomology_of_injective {f : P ⟶ X} (h : ∀ i, Function.Injective (homologyMap f i).hom) : InjectiveOnCohomology f := by
  intro i z hz hy
  obtain ⟨c, rfl⟩ := exists_cycle P i z hz
  refine (class_zero P i c).1 (h i ?_)
  rw [map_zero, (class_map f i c).1, class_zero, (class_map f i c).2]
  exact hy

theorem cohomologyImageContained_of_range_le {f : P ⟶ X} {e : X ⟶ X} {m : ℕ}
    (h : ∀ i, i ≤ m → LinearMap.range (homologyMap e i).hom ≤ LinearMap.range (homologyMap f i).hom) : CohomologyImageContained f e m := by
  intro i hi x hx
  obtain ⟨c, rfl⟩ := exists_cycle X i x hx
  obtain ⟨η, hη⟩ := h i hi (LinearMap.mem_range_self _ ((X.homologyπ i).hom c))
  obtain ⟨z, rfl⟩ := class_surj P i η
  rw [(class_map f i z).1, (class_map e i c).1] at hη
  have h0 : (X.homologyπ i).hom ((cyclesMap e i).hom c - (cyclesMap f i).hom z) = 0 := by rw [map_sub, hη, sub_self]
  obtain ⟨y, hy⟩ := (class_zero X i _).1 h0
  rw [map_sub, (class_map f i z).2, (class_map e i c).2] at hy
  exact ⟨_, y, iCycles_cyc P i z, by rw [hy]; abel⟩

theorem Hq.of_homotopy {φ ψ : P ⟶ Q} (h : Homotopy φ ψ) : Hq φ ψ := by
  refine ⟨fun j => (h.hom j (j - 1)).hom, fun j x => ?_⟩
  have hp : (ComplexShape.up ℕ).prev j = j - 1 := by cases j <;> simp
  have hn : (ComplexShape.up ℕ).next j = j + 1 := by simp
  have e1 : dNext j h.hom = P.d j (j + 1) ≫ h.hom (j + 1) j := dNext_eq h.hom (show (ComplexShape.up ℕ).Rel j (j + 1) by simp)
  have e2 : prevD j h.hom = h.hom j (j - 1) ≫ Q.d (j - 1) j := by
    rcases j with _ | l
    · simp [prevD]
    · exact prevD_eq h.hom (show (ComplexShape.up ℕ).Rel l (l + 1) by simp)
  have := congrArg (fun u => u.hom x) (h.comm j)
  rw [e1, e2] at this
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  change _ = _ + (h.hom (j + 1) j).hom _
  simp only [ev, this, dd]
  abel

theorem exists_idem {G : Type} [Monoid G] [Finite G] (u : G) : ∃ N, 0 < N ∧ u ^ N * u ^ N = u ^ N := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => u ^ k)
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  replace hab : u ^ a = u ^ b := hab
  have per : ∀ j, a ≤ j → u ^ (j + (b - a)) = u ^ j := by
    intro j hj
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show a + c + (b - a) = b + c by omega, pow_add, ← hab, ← pow_add]
  have per' : ∀ k j, a ≤ j → u ^ (j + k * (b - a)) = u ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      rw [show j + (k + 1) * (b - a) = j + k * (b - a) + (b - a) by ring, per _ (by omega), ih j hj]
  refine ⟨(a + 1) * (b - a), Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [← pow_add, per' (a + 1) _ (le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_right _ (by omega)))]

theorem idem_mul {G : Type} [Monoid G] {u : G} {N : ℕ} (h : u ^ N * u ^ N = u ^ N) :
    ∀ k, 0 < k → u ^ (N * k) = u ^ N
  | 1, _ => by rw [mul_one]
  | k + 2, _ => by rw [show N * (k + 2) = N * (k + 1) + N by ring, pow_add, idem_mul h (k + 1) (by omega), h]

variable {M : Type} [AddCommGroup M] [Module R M]

theorem fittingInvertiblePart_eq {u : M →ₗ[R] M} {N : ℕ} (hN : 0 < N) (h : u ^ N * u ^ N = u ^ N) :
    fittingInvertiblePart u = LinearMap.range (u ^ N) := by
  refine le_antisymm (iInf_le _ N) (le_iInf fun k => ?_)
  have hk : k ≤ N * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hN)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  rw [← idem_mul h (k + 1) k.succ_pos, hl, pow_add, Module.End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

theorem fittingNilpotentPart_eq {u : M →ₗ[R] M} {N : ℕ} (hN : 0 < N) (h : u ^ N * u ^ N = u ^ N) :
    fittingNilpotentPart u = LinearMap.ker (u ^ N) := by
  refine le_antisymm (iSup_le fun k => ?_) (le_iSup (fun k => LinearMap.ker (u ^ k)) N)
  have hk : k ≤ N * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hN)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hk
  rw [← idem_mul h (k + 1) k.succ_pos, hl, add_comm, pow_add, Module.End.mul_eq_comp]
  exact LinearMap.ker_le_ker_comp _ _

def fittingPart (b : Bool) (u : M →ₗ[R] M) : Submodule R M := if b then fittingInvertiblePart u else fittingNilpotentPart u

abbrev hm (φ : X ⟶ X) (i : ℕ) : X.homology i →ₗ[R] X.homology i := (homologyMap φ i).hom

theorem cohomologyEnd_comp₂ (φ ψ : X ⟶ X) (i : ℕ) : hm (φ ≫ ψ) i = hm ψ i * hm φ i := by
  rw [hm, HomologicalComplex.homologyMap_comp]
  rfl

theorem cohomologyEnd_id (i : ℕ) : hm (𝟙 X) i = 1 := by
  rw [hm, HomologicalComplex.homologyMap_id]
  rfl

theorem cohomologyEnd_sub (φ ψ : X ⟶ X) (i : ℕ) : hm (φ - ψ) i = hm φ i - hm ψ i := by
  rw [hm, HomologicalComplex.homologyMap_sub]
  rfl

theorem hm_pw_eq_pow (φ : X ⟶ X) (i : ℕ) : ∀ r, hm (pw φ r) i = hm φ i ^ r
  | 0 => cohomologyEnd_id i
  | r + 1 => by rw [pw, cohomologyEnd_comp₂, hm_pw_eq_pow φ i r, pow_succ']

theorem exists_proj {α : Type} [Fintype α] (s : α → Bool) (op : α → (X ⟶ X)) (m : ℕ)
    (hfin : ∀ i, i ≤ m → Finite (X.homology i))
    (hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i))
    (S : (X ⟶ X) → Prop) (h1 : S (𝟙 X)) (hc : ∀ φ ψ, S φ → S ψ → S (φ ≫ ψ)) (hs : ∀ φ ψ, S φ → S ψ → S (φ - ψ))
    (hop : ∀ u, S (op u)) :
    ∃ e, S e ∧ ∀ i, i ≤ m → LinearMap.range (hm e i) ≤ (⨅ u, fittingPart (s u) (hm (op u) i)) ∧
      ∀ x ∈ (⨅ u, fittingPart (s u) (hm (op u) i)), hm e i x = x := by
  classical
  suffices ∀ F : Finset α, ∃ e, S e ∧ ∀ i, i ≤ m → (∀ v, Commute (hm e i) (hm (op v) i)) ∧
      LinearMap.range (hm e i) ≤ (⨅ u ∈ F, fittingPart (s u) (hm (op u) i)) ∧
        ∀ x ∈ (⨅ u ∈ F, fittingPart (s u) (hm (op u) i)), hm e i x = x by
    obtain ⟨e, he, h⟩ := this Finset.univ
    exact ⟨e, he, fun i hi => by simpa using (h i hi).2⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨𝟙 X, h1, fun i _ => ⟨fun v => by rw [cohomologyEnd_id]; exact Commute.one_left _, by simp, fun x _ => by rw [cohomologyEnd_id]; rfl⟩⟩
  | @insert u F hu ih =>
    obtain ⟨e, he, hE⟩ := ih
    have hN : ∀ k, k ≤ m + 1 → ∃ N, 0 < N ∧ ∀ i, i < k → hm (op u) i ^ N * hm (op u) i ^ N = hm (op u) i ^ N := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      | succ k ih =>
        intro hk
        obtain ⟨N, hN0, hN⟩ := ih (by omega)
        have := hfin k (by omega)
        have : Finite (X.homology k →ₗ[R] X.homology k) := Finite.of_injective _ DFunLike.coe_injective
        obtain ⟨M, hM0, hM⟩ := exists_idem (hm (op u) k)
        refine ⟨N * M, Nat.mul_pos hN0 hM0, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
        · rw [idem_mul (hN i h) M hM0, hN i h]
        · subst h
          rw [mul_comm N M, idem_mul hM N hN0, hM]
    obtain ⟨N, hN0, hN⟩ := hN (m + 1) le_rfl
    have hS : ∀ r, S (pw (op u) r) := by
      intro r
      induction r with
      | zero => exact h1
      | succ r ih => exact hc _ _ ih (hop u)
    let π : X ⟶ X := if s u then pw (op u) N else 𝟙 X - pw (op u) N
    refine ⟨e ≫ π, hc _ _ he ?_, fun i hi => ?_⟩
    · by_cases h : s u = true <;> simp only [π, h, if_true, Bool.false_eq_true, if_false]
      exacts [hS N, hs _ _ h1 (hS N)]
    obtain ⟨ec, er, ef⟩ := hE i hi
    have idem := hN i (by omega)
    have hπc : ∀ w, Commute (hm (op u) i) w → Commute (hm π i) w := by
      intro w hw
      by_cases h : s u = true <;> simp only [π, h, if_true, Bool.false_eq_true, if_false]
      · rw [hm_pw_eq_pow]; exact hw.pow_left N
      · rw [cohomologyEnd_sub, cohomologyEnd_id, hm_pw_eq_pow]; exact (Commute.one_left w).sub_left (hw.pow_left N)
    have hπ : LinearMap.range (hm π i) ≤ fittingPart (s u) (hm (op u) i) ∧
        ∀ x ∈ fittingPart (s u) (hm (op u) i), hm π i x = x := by
      by_cases h : s u = true <;> simp only [π, h, fittingPart, if_true, Bool.false_eq_true, if_false]
      · rw [hm_pw_eq_pow, fittingInvertiblePart_eq hN0 idem]
        refine ⟨le_rfl, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact LinearMap.congr_fun idem y
      · rw [cohomologyEnd_sub, cohomologyEnd_id, hm_pw_eq_pow, fittingNilpotentPart_eq hN0 idem]
        refine ⟨?_, fun x hx => by simp [LinearMap.mem_ker.1 hx]⟩
        rintro _ ⟨y, rfl⟩
        have := LinearMap.congr_fun idem y
        rw [Module.End.mul_apply] at this
        simp [this]
    refine ⟨fun v => ?_, ?_, ?_⟩
    · rw [cohomologyEnd_comp₂]
      exact (hπc _ (hcomm i hi u v)).mul_left (ec v)
    · rintro _ ⟨y, rfl⟩
      rw [Finset.iInf_insert, cohomologyEnd_comp₂, Module.End.mul_apply]
      refine ⟨hπ.1 (LinearMap.mem_range_self _ _), er ⟨hm π i y, ?_⟩⟩
      exact LinearMap.congr_fun (hπc _ (ec u).symm).eq.symm y
    · intro x hx
      rw [Finset.iInf_insert] at hx
      rw [cohomologyEnd_comp₂, Module.End.mul_apply, ef x hx.2, hπ.2 x hx.1]

theorem part3_eq {ι κ : Type} (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X)) (i : ℕ) :
    InvertibleNilpotentSummand X ι κ U N i = ⨅ u : ι ⊕ κ, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u) (hm (Sum.elim U N u) i) := by
  rw [iInf_sum]
  rfl

end ArtinGaloisProofs.CochainHomotopyLifting
