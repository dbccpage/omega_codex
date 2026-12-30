import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.ReductionOfComplexes
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap)
open ArtinGaloisProofs.CochainHomotopyLifting
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {R' R : Type} [CommRing R'] [CommRing R]

theorem exists_N {T : Type} [CommRing T] {X : CochainComplex (ModuleCat.{0} T) ℕ} (φ : X ⟶ X) (m : ℕ)
    (hfin : ∀ i, i ≤ m → Finite (X.homology i)) :
    ∀ k, k ≤ m + 1 → ∃ N, 0 < N ∧ ∀ i, i < k → hm φ i ^ N * hm φ i ^ N = hm φ i ^ N := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨N, hN0, hN⟩ := ih (by omega)
    have := hfin k (by omega)
    have : Finite (X.homology k →ₗ[T] X.homology k) := Finite.of_injective _ DFunLike.coe_injective
    obtain ⟨M, hM0, hM⟩ := exists_idem (hm φ k)
    refine ⟨N * M, Nat.mul_pos hN0 hM0, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
    · rw [idem_mul (hN i h) M hM0, hN i h]
    · subst h
      rw [mul_comm N M, idem_mul hM N hN0, hM]

def Proj {T : Type} [CommRing T] {X : CochainComplex (ModuleCat.{0} T) ℕ} {α : Type} (F : Finset α) (s : α → Bool)
    (op : α → (X ⟶ X)) (e : X ⟶ X) (m : ℕ) : Prop :=
  ∀ i, i ≤ m → (∀ v, Commute (hm e i) (hm (op v) i)) ∧
    LinearMap.range (hm e i) ≤ (⨅ u ∈ F, fittingPart (s u) (hm (op u) i)) ∧
    ∀ x ∈ (⨅ u ∈ F, fittingPart (s u) (hm (op u) i)), hm e i x = x

theorem proj_step {T : Type} [CommRing T] {X : CochainComplex (ModuleCat.{0} T) ℕ} {α : Type} [DecidableEq α]
    (F : Finset α) (s : α → Bool) (op : α → (X ⟶ X)) (e : X ⟶ X) (m N : ℕ) (u : α) (hN0 : 0 < N)
    (hN : ∀ i, i ≤ m → hm (op u) i ^ N * hm (op u) i ^ N = hm (op u) i ^ N)
    (hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i)) (hE : Proj F s op e m) :
    Proj (insert u F) s op (e ≫ if s u then pw (op u) N else 𝟙 X - pw (op u) N) m := by
  intro i hi
  obtain ⟨ec, er, ef⟩ := hE i hi
  have idem := hN i hi
  generalize hπd : (if s u then pw (op u) N else 𝟙 X - pw (op u) N) = π
  have hπc : ∀ w, Commute (hm (op u) i) w → Commute (hm π i) w := by
    intro w hw
    subst hπd
    by_cases h : s u = true <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · rw [hm_pw_eq_pow]; exact hw.pow_left N
    · rw [cohomologyEnd_sub, cohomologyEnd_id, hm_pw_eq_pow]; exact (Commute.one_left w).sub_left (hw.pow_left N)
  have hπ : LinearMap.range (hm π i) ≤ fittingPart (s u) (hm (op u) i) ∧
      ∀ x ∈ fittingPart (s u) (hm (op u) i), hm π i x = x := by
    subst hπd
    by_cases h : s u = true <;> simp only [h, fittingPart, if_true, Bool.false_eq_true, if_false]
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

theorem exists_proj₂ {X' : CochainComplex (ModuleCat.{0} R') ℕ} {X : CochainComplex (ModuleCat.{0} R) ℕ}
    {α : Type} [Fintype α] (s : α → Bool) (op' : α → (X' ⟶ X')) (op : α → (X ⟶ X)) (m : ℕ)
    (hfin' : ∀ i, i ≤ m → Finite (X'.homology i)) (hfin : ∀ i, i ≤ m → Finite (X.homology i))
    (hcomm' : ∀ i, i ≤ m → ∀ u v, Commute (hm (op' u) i) (hm (op' v) i))
    (hcomm : ∀ i, i ≤ m → ∀ u v, Commute (hm (op u) i) (hm (op v) i))
    (S : (X' ⟶ X') → (X ⟶ X) → Prop) (h1 : S (𝟙 X') (𝟙 X))
    (hc : ∀ φ ψ φ' ψ', S φ φ' → S ψ ψ' → S (φ ≫ ψ) (φ' ≫ ψ'))
    (hs : ∀ φ ψ φ' ψ', S φ φ' → S ψ ψ' → S (φ - ψ) (φ' - ψ')) (hop : ∀ u, S (op' u) (op u)) :
    ∃ e' e, S e' e ∧ ∀ i, i ≤ m →
      (LinearMap.range (hm e' i) ≤ (⨅ u, fittingPart (s u) (hm (op' u) i)) ∧
        ∀ x ∈ (⨅ u, fittingPart (s u) (hm (op' u) i)), hm e' i x = x) ∧
      (LinearMap.range (hm e i) ≤ (⨅ u, fittingPart (s u) (hm (op u) i)) ∧
        ∀ x ∈ (⨅ u, fittingPart (s u) (hm (op u) i)), hm e i x = x) := by
  classical
  suffices ∀ F : Finset α, ∃ e' e, S e' e ∧ Proj F s op' e' m ∧ Proj F s op e m by
    obtain ⟨e', e, he, h', h⟩ := this Finset.univ
    exact ⟨e', e, he, fun i hi => ⟨by simpa using (h' i hi).2, by simpa using (h i hi).2⟩⟩
  intro F
  induction F using Finset.induction with
  | empty =>
    exact ⟨𝟙 X', 𝟙 X, h1, fun i _ => ⟨fun v => by rw [cohomologyEnd_id]; exact Commute.one_left _, by simp,
      fun x _ => by rw [cohomologyEnd_id]; rfl⟩, fun i _ => ⟨fun v => by rw [cohomologyEnd_id]; exact Commute.one_left _, by simp,
      fun x _ => by rw [cohomologyEnd_id]; rfl⟩⟩
  | @insert u F hu ih =>
    obtain ⟨e', e, he, hE', hE⟩ := ih
    obtain ⟨N', hN0', hN'⟩ := exists_N (op' u) m hfin' (m + 1) le_rfl
    obtain ⟨N₁, hN0₁, hN₁⟩ := exists_N (op u) m hfin (m + 1) le_rfl
    have hN : ∀ i, i ≤ m → hm (op u) i ^ (N' * N₁) * hm (op u) i ^ (N' * N₁) = hm (op u) i ^ (N' * N₁) := fun i hi => by
      rw [mul_comm N', idem_mul (hN₁ i (by omega)) N' hN0', hN₁ i (by omega)]
    have hN2 : ∀ i, i ≤ m → hm (op' u) i ^ (N' * N₁) * hm (op' u) i ^ (N' * N₁) = hm (op' u) i ^ (N' * N₁) := fun i hi => by
      rw [idem_mul (hN' i (by omega)) N₁ hN0₁, hN' i (by omega)]
    have hS : ∀ r, S (pw (op' u) r) (pw (op u) r) := by
      intro r
      induction r with
      | zero => exact h1
      | succ r ih => exact hc _ _ _ _ ih (hop u)
    refine ⟨e' ≫ (if s u then pw (op' u) (N' * N₁) else 𝟙 X' - pw (op' u) (N' * N₁)),
      e ≫ (if s u then pw (op u) (N' * N₁) else 𝟙 X - pw (op u) (N' * N₁)), hc _ _ _ _ he ?_,
      proj_step F s op' e' m _ u (Nat.mul_pos hN0' hN0₁) hN2 hcomm' hE',
      proj_step F s op e m _ u (Nat.mul_pos hN0' hN0₁) hN hcomm hE⟩
    by_cases h : s u = true <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    exacts [hS _, hs _ _ _ _ h1 (hS _)]

variable {q : R' →+* R} {P' X' Y' : CochainComplex (ModuleCat.{0} R') ℕ} {P X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem eff_red {ρ : Red q P' P} {σ : Red q X' X} {f' : P' ⟶ X'} {f : P ⟶ X} {e' : X' ⟶ X'} {e : X ⟶ X} {m : ℕ}
    (hP : Nice P m) (hf : IsReductionOfChainMap ρ σ f' f) (he : IsReductionOfChainMap σ σ e' e) (h : Eff f' e' m) (hY : Nice Y' m)
    (u : X' ⟶ Y') (v : Y' ⟶ X') (huv : Hq (u ≫ v) (𝟙 X'))
    (hid : ∀ i, i ≤ m → ∀ x ∈ LinearMap.range (hm e i), hm e i x = x) : Eff f e m := by
  obtain ⟨hP', hinj', himg', a, b, ha, hba, hab⟩ := h
  obtain ⟨g, r, hg⟩ := exists_lift ha hinj' himg' hY.1 hY.2 v
  have hr : Hq ((u ≫ g) ≫ f') (pw e' r) := by
    have h1 : Hq ((u ≫ v) ≫ pw e' r) ((u ≫ g) ≫ f') := by simpa using hg.whiskerL u
    exact h1.symm.trans (by simpa using huv.whiskerR (pw e' r))
  have hfr : Hq (f' ≫ u ≫ g) (pw a r) := Eff.unique ⟨hP', hinj', himg', a, b, ha, hba, hab⟩ hP'
    ((by simpa using hr.whiskerL f' : Hq ((f' ≫ u ≫ g) ≫ f') (f' ≫ pw e' r)).trans (elementwiseHomotopic_pow_comm ha r).symm)
  obtain ⟨s, hs⟩ := exists_rel σ ρ (u ≫ g)
  obtain ⟨a₀, ha₀⟩ := exists_rel ρ ρ a
  obtain ⟨b₀, hb₀⟩ := exists_rel ρ ρ b
  have hA : Hq (a₀ ≫ f) (f ≫ e) := (ha₀.comp hf).hom (hf.comp he) ha
  have hBA : Hq (b₀ ≫ a₀) (𝟙 P) := (hb₀.comp ha₀).hom (IsReductionOfChainMap.id ρ) hba
  have hAB : Hq (a₀ ≫ b₀) (𝟙 P) := (ha₀.comp hb₀).hom (IsReductionOfChainMap.id ρ) hab
  have hSF : Hq (s ≫ f) (pw e r) := (hs.comp hf).hom (he.pw r) hr
  have hFS : Hq (f ≫ s) (pw a₀ r) := (hf.comp hs).hom (ha₀.pw r) hfr
  have H : ∀ {A B C : CochainComplex (ModuleCat.{0} R) ℕ} (φ : A ⟶ B) (ψ : B ⟶ C) (i : ℕ) (x : A.homology i),
      (homologyMap (φ ≫ ψ) i).hom x = (homologyMap ψ i).hom ((homologyMap φ i).hom x) := fun φ ψ i x => by
    rw [HomologicalComplex.homologyMap_comp]; rfl
  refine eff_of hP (fun i x y hxy => ?_) (fun i hi => ?_) (fun i hi => ?_) ⟨a₀, hA⟩
  · have h1 : ∀ z, (homologyMap (pw b₀ r) i).hom ((homologyMap (pw a₀ r) i).hom z) = z := fun z => by
      rw [← H, (elementwiseHomotopic_pow_comp_pow_id hAB r).homology i, HomologicalComplex.homologyMap_id]; rfl
    have h2 : ∀ z, (homologyMap (pw a₀ r) i).hom z = (homologyMap s i).hom ((homologyMap f i).hom z) := fun z => by
      rw [← H, hFS.homology i]
    rw [← h1 x, ← h1 y, h2, h2, hxy]
  · intro x hx
    have hfix : hm e i x = x := hid i hi x hx
    have hpow : ∀ k, (hm e i ^ k) x = x := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, Module.End.mul_apply, hfix, ih]
    refine ⟨(homologyMap s i).hom x, ?_⟩
    rw [← H, hSF.homology i]
    exact (LinearMap.congr_fun (hm_pw_eq_pow e i r) x).trans (hpow r)
  · rintro x ⟨y, rfl⟩
    refine hid i hi _ ⟨(homologyMap f i).hom ((homologyMap b₀ i).hom y), ?_⟩
    have h1 : (homologyMap a₀ i).hom ((homologyMap b₀ i).hom y) = y := by
      rw [← H, hBA.homology i, HomologicalComplex.homologyMap_id]; rfl
    change (homologyMap e i).hom _ = _
    rw [← H, ← hA.homology i, H, h1]

theorem transport {P₁ P₂ : CochainComplex (ModuleCat.{0} R) ℕ} {f₁ : P₁ ⟶ X} {f₂ : P₂ ⟶ X} {e : X ⟶ X} {m : ℕ}
    (h₁ : Eff f₁ e m) (h₂ : Eff f₂ e m) : ∃ g : P₁ ⟶ P₂, ∃ g' : P₂ ⟶ P₁, Hq (g ≫ g') (𝟙 P₁) ∧ Hq (g' ≫ g) (𝟙 P₂) ∧
      ∀ (ω : X ⟶ X) (t₁ : P₁ ⟶ P₁) (t₂ : P₂ ⟶ P₂), Hq (t₁ ≫ f₁) (f₁ ≫ ω) → Hq (t₂ ≫ f₂) (f₂ ≫ ω) →
        Hq (g ≫ t₂ ≫ g') t₁ := by
  obtain ⟨g, hg⟩ := h₂.lift h₁
  obtain ⟨g', hg'⟩ := h₁.lift h₂
  have i1 : Hq ((g ≫ g') ≫ f₁) (𝟙 P₁ ≫ f₁) := by
    simpa using ((hg'.whiskerL g).symm.trans hg.symm)
  have i2 : Hq ((g' ≫ g) ≫ f₂) (𝟙 P₂ ≫ f₂) := by
    simpa using ((hg.whiskerL g').symm.trans hg'.symm)
  refine ⟨g, g', h₁.unique h₁.1 i1, h₂.unique h₂.1 i2, fun ω t₁ t₂ k₁ k₂ => h₁.unique h₁.1 ?_⟩
  have s1 : Hq ((g ≫ t₂ ≫ g') ≫ f₁) (g ≫ t₂ ≫ f₂) := by
    simpa using ((hg'.symm.whiskerL t₂).whiskerL g)
  have s2 : Hq (g ≫ t₂ ≫ f₂) (f₁ ≫ ω) := by
    have := k₂.whiskerL g
    exact this.trans (by simpa using (hg.symm.whiskerR ω))
  exact (s1.trans s2).trans k₁.symm

end ArtinGaloisProofs.MinimalComplexReduction
