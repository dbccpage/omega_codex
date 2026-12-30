import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial Opposite Limits
open CategoryTheory.SimplicialObject

variable {W : Type} [CommRing W]

section Split
variable {X : SimplicialObject (ModuleCat.{0} W)} (s : Splitting X)

theorem splitting_inj_π_same {Δ : SimplexCategoryᵒᵖ} (A : Splitting.IndexSet Δ) (y : s.N A.1.unop.len) :
    (s.πSummand A).hom (((s.cofan Δ).inj A).hom y) = y :=
  congrArg (fun f => ModuleCat.Hom.hom f y) (s.cofan_inj_πSummand_eq_id A)

theorem splitting_inj_π_ne {Δ : SimplexCategoryᵒᵖ} (A B : Splitting.IndexSet Δ) (h : B ≠ A)
    (y : s.N A.1.unop.len) : (s.πSummand B).hom (((s.cofan Δ).inj A).hom y) = 0 :=
  congrArg (fun f => ModuleCat.Hom.hom f y) (s.cofan_inj_πSummand_eq_zero A B h)

theorem splitting_sum_apply (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) :
    ∑ A : Splitting.IndexSet Δ, ((s.cofan Δ).inj A).hom ((s.πSummand A).hom x) = x := by
  have := congrArg (fun f => f.hom x) (s.decomposition_id Δ)
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_sum, LinearMap.coe_sum,
    Finset.sum_apply] at this
  exact this.symm

def splitEquiv (Δ : SimplexCategoryᵒᵖ) : X.obj Δ ≃ₗ[W] (∀ A : Splitting.IndexSet Δ, s.N A.1.unop.len) where
  toFun x A := (s.πSummand A).hom x
  invFun y := ∑ A : Splitting.IndexSet Δ, ((s.cofan Δ).inj A).hom (y A)
  map_add' x y := by funext A; simp
  map_smul' c x := by funext A; simp
  left_inv x := splitting_sum_apply s Δ x
  right_inv y := by
    funext A
    simp only [map_sum]
    rw [Finset.sum_eq_single A]
    · exact splitting_inj_π_same s A (y A)
    · intro B _ hB
      exact splitting_inj_π_ne s B A (Ne.symm hB) (y B)
    · simp

theorem free_of_splitting [∀ n, Module.Free W (s.N n)] (Δ : SimplexCategoryᵒᵖ) : Module.Free W (X.obj Δ) :=
  Module.Free.of_equiv (splitEquiv s Δ).symm

theorem finite_of_splitting [∀ n, Module.Finite W (s.N n)] (Δ : SimplexCategoryᵒᵖ) : Module.Finite W (X.obj Δ) :=
  Module.Finite.equiv (splitEquiv s Δ).symm

omit [CommRing W] in
theorem trace_eq_sum_blocks {W : Type} [CommRing W] {ι : Type} [Fintype ι] {Y : ModuleCat.{0} W}
    {N : ι → ModuleCat.{0} W} [Module.Free W Y] [Module.Finite W Y] [∀ i, Module.Free W (N i)]
    [∀ i, Module.Finite W (N i)] (inj : ∀ i, N i ⟶ Y) (π : ∀ i, Y ⟶ N i) (hid : ∀ i, inj i ≫ π i = 𝟙 _)
    (hdec : 𝟙 Y = ∑ i, π i ≫ inj i) (Φ : Y ⟶ Y) (ψ : ∀ i, N i ⟶ N i) (hψ : ∀ i, inj i ≫ Φ = ψ i ≫ inj i) :
    LinearMap.trace W Y Φ.hom = ∑ i, LinearMap.trace W (N i) (ψ i).hom := by
  have hΦ : Φ = ∑ i, π i ≫ ψ i ≫ inj i := by
    conv_lhs => rw [← Category.id_comp Φ, hdec]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, hψ]
  rw [hΦ, ModuleCat.hom_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    ← ModuleCat.hom_comp, hid, ModuleCat.hom_id, LinearMap.id_comp]

theorem trace_app_eq_sum_of_splitting [∀ n, Module.Free W (s.N n)] [∀ n, Module.Finite W (s.N n)]
    (Φ : X ⟶ X) (ψ : ∀ n, s.N n ⟶ s.N n) (hψ : ∀ n, s.ι n ≫ Φ.app (op ⦋n⦌) = ψ n ≫ s.ι n)
    (Δ : SimplexCategoryᵒᵖ) :
    LinearMap.trace W _ (Φ.app Δ).hom = ∑ A : Splitting.IndexSet Δ, LinearMap.trace W _ (ψ A.1.unop.len).hom := by
  have := free_of_splitting s Δ
  have := finite_of_splitting s Δ
  have key : ∀ A : Splitting.IndexSet Δ, (s.cofan Δ).inj A ≫ Φ.app Δ = ψ _ ≫ (s.cofan Δ).inj A := by
    intro A
    rw [s.cofan_inj_comp_app, Splitting.φ, hψ, Category.assoc, ← Splitting.cofan_inj_eq]
  exact trace_eq_sum_blocks (Y := X.obj Δ) (N := fun A : Splitting.IndexSet Δ => s.N A.1.unop.len)
    (fun A => (s.cofan Δ).inj A) (fun A => s.πSummand A) (fun A => s.cofan_inj_πSummand_eq_id A)
    (s.decomposition_id Δ) (Φ.app Δ) (fun A => ψ A.1.unop.len) key

end Split


section Count
open Finset

def cntBelow {m : ℕ} (s : Finset (Fin m)) (k : ℕ) : ℕ := (s.filter (fun u : Fin m => (u : ℕ) < k)).card

theorem cntBelow_zero {m : ℕ} (s : Finset (Fin m)) : cntBelow s 0 = 0 := by
  simp [cntBelow]

theorem cntBelow_succ {m : ℕ} (s : Finset (Fin m)) (k : ℕ) (hk : k < m) :
    cntBelow s (k + 1) = cntBelow s k + if (⟨k, hk⟩ : Fin m) ∈ s then 1 else 0 := by
  unfold cntBelow
  have hsplit : s.filter (fun u : Fin m => (u : ℕ) < k + 1) =
      s.filter (fun u : Fin m => (u : ℕ) < k) ∪ s.filter (fun u : Fin m => (u : ℕ) = k) := by
    ext u
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hu, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
      · exact ⟨hu, by omega⟩
      · exact ⟨hu, by omega⟩
  rw [hsplit, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨⟨k, hk⟩, ?_⟩
      ext u
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, hu⟩
        exact Fin.ext hu
      · rintro rfl
        exact ⟨h, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro u hu hue
      apply h
      have : u = ⟨k, hk⟩ := Fin.ext hue
      rwa [← this]
  · rw [disjoint_filter]
    intro u _ h1 h2
    omega

theorem cntBelow_le_card {m : ℕ} (s : Finset (Fin m)) (k : ℕ) : cntBelow s k ≤ s.card :=
  card_filter_le _ _

theorem cntBelow_of_le {m : ℕ} (s : Finset (Fin m)) (k : ℕ) (hk : m ≤ k) : cntBelow s k = s.card := by
  unfold cntBelow
  rw [filter_true_of_mem]
  intro u _
  have := u.isLt
  omega

theorem cntBelow_mono {m : ℕ} (s : Finset (Fin m)) {k k' : ℕ} (h : k ≤ k') : cntBelow s k ≤ cntBelow s k' := by
  apply card_le_card
  intro u
  simp only [mem_filter]
  rintro ⟨hu, hk⟩
  exact ⟨hu, by omega⟩

theorem cntBelow_succ_le {m : ℕ} (s : Finset (Fin m)) (k : ℕ) (hk : k < m) :
    cntBelow s (k + 1) ≤ cntBelow s k + 1 := by
  rw [cntBelow_succ s k hk]
  split_ifs <;> omega

def jumps {m j : ℕ} (f : Fin (m + 1) → Fin (j + 1)) : Finset (Fin m) :=
  univ.filter (fun t : Fin m => f t.castSucc ≠ f t.succ)

section SurjMono
variable {m j : ℕ} (f : Fin (m + 1) →o Fin (j + 1)) (hf : Function.Surjective f)
include hf

theorem surjMono_zero : f 0 = 0 := by
  obtain ⟨a, ha⟩ := hf 0
  have := f.monotone (Fin.zero_le a)
  rw [ha] at this
  exact le_antisymm this (Fin.zero_le _)

theorem surjMono_last : f (Fin.last m) = Fin.last j := by
  obtain ⟨a, ha⟩ := hf (Fin.last j)
  have := f.monotone (Fin.le_last a)
  rw [ha] at this
  exact le_antisymm (Fin.le_last _) this

theorem surjMono_step (t : Fin m) :
    (f t.succ : ℕ) = f t.castSucc + if f t.castSucc ≠ f t.succ then 1 else 0 := by
  have hle : f t.castSucc ≤ f t.succ := f.monotone (Fin.castSucc_le_succ t)
  have hle' : (f t.castSucc : ℕ) ≤ f t.succ := hle
  have hstep : (f t.succ : ℕ) ≤ f t.castSucc + 1 := by
    by_contra hcon
    push Not at hcon
    have hv : (f t.castSucc : ℕ) + 1 < j + 1 := by
      have := (f t.succ).isLt
      omega
    obtain ⟨a, ha⟩ := hf ⟨f t.castSucc + 1, hv⟩
    rcases le_or_gt a t.castSucc with h | h
    · have := f.monotone h
      rw [ha] at this
      have : ((⟨(f t.castSucc : ℕ) + 1, hv⟩ : Fin (j + 1)) : ℕ) ≤ f t.castSucc := this
      simp at this
    · have h' : t.succ ≤ a := by
        rw [Fin.le_def]
        rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc] at h
        simp only [Fin.val_succ]
        omega
      have := f.monotone h'
      rw [ha] at this
      have : (f t.succ : ℕ) ≤ (f t.castSucc : ℕ) + 1 := this
      omega
  split_ifs with h
  · have : (f t.castSucc : ℕ) ≠ f t.succ := fun e => h (Fin.ext e)
    omega
  · push Not at h
    rw [h]
    simp

theorem surjMono_eq_cnt (k : ℕ) (hk : k < m + 1) : (f ⟨k, hk⟩ : ℕ) = cntBelow (jumps f) k := by
  induction k with
  | zero =>
    rw [cntBelow_zero]
    have := surjMono_zero f hf
    exact congrArg Fin.val this
  | succ k ih =>
    have hkm : k < m := by omega
    have e1 : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).succ := rfl
    have e2 : (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc := rfl
    rw [e1, surjMono_step f hf, ← e2, ih (by omega), cntBelow_succ _ k hkm]
    congr 1
    simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

theorem card_jumps : (jumps f).card = j := by
  have h1 := surjMono_eq_cnt f hf m (Nat.lt_succ_self m)
  rw [cntBelow_of_le _ m le_rfl] at h1
  have h2 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [h2, surjMono_last f hf] at h1
  simpa using h1.symm

end SurjMono

def fromJumps {m j : ℕ} (s : Finset (Fin m)) (hs : s.card = j) : Fin (m + 1) →o Fin (j + 1) where
  toFun t := ⟨cntBelow s t, Nat.lt_succ_of_le (hs ▸ cntBelow_le_card s t)⟩
  monotone' a b h := by
    rw [Fin.mk_le_mk]
    exact cntBelow_mono s (Fin.le_def.1 h)

theorem fromJumps_apply {m j : ℕ} (s : Finset (Fin m)) (hs : s.card = j) (t : Fin (m + 1)) :
    ((fromJumps s hs t : Fin (j + 1)) : ℕ) = cntBelow s t := rfl

theorem fromJumps_surjective {m j : ℕ} (s : Finset (Fin m)) (hs : s.card = j) :
    Function.Surjective (fromJumps s hs) := by
  intro v
  have hex : ∃ k, (v : ℕ) ≤ cntBelow s k := ⟨m, by rw [cntBelow_of_le s m le_rfl, hs]; exact Nat.lt_succ_iff.1 v.isLt⟩
  classical
  let k0 := Nat.find hex
  have hk0 : (v : ℕ) ≤ cntBelow s k0 := Nat.find_spec hex
  have hk0m : k0 ≤ m := Nat.find_min' hex (by rw [cntBelow_of_le s m le_rfl, hs]; exact Nat.lt_succ_iff.1 v.isLt)
  refine ⟨⟨k0, by omega⟩, ?_⟩
  apply Fin.ext
  rw [fromJumps_apply]
  show cntBelow s k0 = v
  rcases Nat.eq_zero_or_pos k0 with h0 | hpos
  · rw [h0, cntBelow_zero] at hk0 ⊢
    omega
  · obtain ⟨k, hk⟩ : ∃ k, k0 = k + 1 := ⟨k0 - 1, by omega⟩
    have hlt : ¬ (v : ℕ) ≤ cntBelow s k := Nat.find_min hex (by omega)
    have := cntBelow_succ_le s k (by omega)
    rw [hk] at hk0 ⊢
    omega

theorem jumps_fromJumps {m j : ℕ} (s : Finset (Fin m)) (hs : s.card = j) : jumps (fromJumps s hs) = s := by
  ext t
  simp only [jumps, mem_filter, mem_univ, true_and]
  rw [Ne, Fin.ext_iff, fromJumps_apply, fromJumps_apply]
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [cntBelow_succ s t t.isLt]
  simp only [Fin.eta]
  split_ifs with h <;> simp [h]

theorem fromJumps_jumps {m j : ℕ} (f : Fin (m + 1) →o Fin (j + 1)) (hf : Function.Surjective f) :
    fromJumps (jumps f) (card_jumps f hf) = f := by
  ext t
  rw [fromJumps_apply]
  exact (surjMono_eq_cnt f hf t t.isLt).symm

def surjMonoEquiv (m j : ℕ) :
    {f : Fin (m + 1) →o Fin (j + 1) // Function.Surjective f} ≃ {s : Finset (Fin m) // s.card = j} where
  toFun f := ⟨jumps f.1, card_jumps f.1 f.2⟩
  invFun s := ⟨fromJumps s.1 s.2, fromJumps_surjective s.1 s.2⟩
  left_inv f := Subtype.ext (fromJumps_jumps f.1 f.2)
  right_inv s := Subtype.ext (jumps_fromJumps s.1 s.2)

instance instFintypeSubtypeOrderHomFinHAddNatOfNatSurjectiveCoe (m j : ℕ) : Fintype {f : Fin (m + 1) →o Fin (j + 1) // Function.Surjective f} :=
  Fintype.ofEquiv _ (surjMonoEquiv m j).symm

theorem card_surjMono (m j : ℕ) :
    Fintype.card {f : Fin (m + 1) →o Fin (j + 1) // Function.Surjective f} = m.choose j := by
  rw [Fintype.card_congr (surjMonoEquiv m j), Fintype.card_finset_len, Fintype.card_fin]

end Count

section Index

def indexSetEquiv (m : ℕ) : Splitting.IndexSet (op ⦋m⦌) ≃
    Σ j : Fin (m + 1), {f : Fin (m + 1) →o Fin (j + 1) // Function.Surjective f} where
  toFun A := ⟨⟨A.1.unop.len, Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi A.e)⟩,
    ⟨A.e.toOrderHom, SimplexCategory.epi_iff_surjective.1 inferInstance⟩⟩
  invFun p := ⟨op ⦋(p.1 : ℕ)⦌, ⟨SimplexCategory.mkHom p.2.1, SimplexCategory.epi_iff_surjective.2 p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_indexSet {M : Type} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ A : Splitting.IndexSet (op ⦋m⦌), g A.1.unop.len = ∑ j ∈ Finset.range (m + 1), m.choose j • g j := by
  have h1 : ∑ A : Splitting.IndexSet (op ⦋m⦌), g A.1.unop.len =
      ∑ p : (Σ j : Fin (m + 1), {f : Fin (m + 1) →o Fin (j + 1) // Function.Surjective f}), g p.1 :=
    Fintype.sum_equiv (indexSetEquiv m) _ _ (fun A => rfl)
  rw [h1, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, card_surjMono]
  exact Fin.sum_univ_eq_sum_range (fun j => m.choose j • g j) (m + 1)

end Index

section Main
open AlgebraicTopology AlgebraicTopology.DoldKan

variable {K : ChainComplex (ModuleCat.{0} W) ℕ}

theorem gamma_free [∀ j, Module.Free W (K.X j)] (m : ℕ) : Module.Free W ((Γ₀.obj K).obj (op ⦋m⦌)) := by
  have : ∀ n, Module.Free W ((Γ₀.splitting K).N n) := fun n => (inferInstance : Module.Free W (K.X n))
  exact free_of_splitting (Γ₀.splitting K) (op ⦋m⦌)

theorem gamma_finite [∀ j, Module.Finite W (K.X j)] (m : ℕ) : Module.Finite W ((Γ₀.obj K).obj (op ⦋m⦌)) := by
  have : ∀ n, Module.Finite W ((Γ₀.splitting K).N n) := fun n => (inferInstance : Module.Finite W (K.X n))
  exact finite_of_splitting (Γ₀.splitting K) (op ⦋m⦌)

variable (X : SimplicialObject (ModuleCat.{0} W))

def doldKanIso : Γ₀.obj ((normalizedMooreComplex _).obj X) ≅ X :=
  ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} W)).unitIso.app X).symm

theorem doldKanIso_naturality (Φ : X ⟶ X) :
    (doldKanIso X).hom ≫ Φ = Γ₀.map ((normalizedMooreComplex _).map Φ) ≫ (doldKanIso X).hom :=
  ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} W)).unitInv.naturality Φ).symm

def doldKanSplitting : Splitting X :=
  (Γ₀.splitting ((normalizedMooreComplex _).obj X)).ofIso (doldKanIso X)

theorem doldKanSplitting_N (n : ℕ) : (doldKanSplitting X).N n = ((normalizedMooreComplex _).obj X).X n := rfl

theorem doldKanSplitting_ι_comp (Φ : X ⟶ X) (n : ℕ) :
    (doldKanSplitting X).ι n ≫ Φ.app (op ⦋n⦌) = ((normalizedMooreComplex _).map Φ).f n ≫ (doldKanSplitting X).ι n := by
  have h1 := congrArg (fun τ => NatTrans.app τ (op ⦋n⦌)) (doldKanIso_naturality X Φ)
  simp only [NatTrans.comp_app] at h1
  have h2 : (Γ₀.splitting ((normalizedMooreComplex _).obj X)).ι n ≫
      (Γ₀.map ((normalizedMooreComplex _).map Φ)).app (op ⦋n⦌) =
      ((normalizedMooreComplex _).map Φ).f n ≫ (Γ₀.splitting ((normalizedMooreComplex _).obj X)).ι n :=
    (Γ₀'.map ((normalizedMooreComplex _).map Φ)).comm n
  change ((Γ₀.splitting ((normalizedMooreComplex _).obj X)).ι n ≫ (doldKanIso X).hom.app (op ⦋n⦌)) ≫ Φ.app (op ⦋n⦌) =
    ((normalizedMooreComplex _).map Φ).f n ≫
      ((Γ₀.splitting ((normalizedMooreComplex _).obj X)).ι n ≫ (doldKanIso X).hom.app (op ⦋n⦌))
  rw [Category.assoc, h1, ← Category.assoc, h2]
  exact Category.assoc _ _ _

theorem normalized_retract (n : ℕ) :
    (doldKanSplitting X).ι n ≫ (doldKanSplitting X).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) = 𝟙 _ := by
  rw [← Splitting.cofan_inj_id]
  exact (doldKanSplitting X).cofan_inj_πSummand_eq_id _

variable [∀ n, Module.Free W (X.obj n)] [∀ n, Module.Finite W (X.obj n)]

omit [∀ n, Module.Free W (X.obj n)] in
theorem normalized_finite (n : ℕ) : Module.Finite W (((normalizedMooreComplex _).obj X).X n) := by
  refine Module.Finite.of_surjective ((doldKanSplitting X).πSummand (Splitting.IndexSet.id (op ⦋n⦌))).hom ?_
  intro y
  refine ⟨((doldKanSplitting X).ι n).hom y, ?_⟩
  exact congrArg (fun f => ModuleCat.Hom.hom f y) (normalized_retract X n)

theorem normalized_free [IsLocalRing W] (n : ℕ) : Module.Free W (((normalizedMooreComplex _).obj X).X n) := by
  have := normalized_finite X n
  have : Module.Projective W (((normalizedMooreComplex _).obj X).X n) :=
    Module.Projective.of_split ((doldKanSplitting X).ι n).hom
      ((doldKanSplitting X).πSummand (Splitting.IndexSet.id (op ⦋n⦌))).hom
      (congrArg ModuleCat.Hom.hom (normalized_retract X n))
  exact Module.free_of_flat_of_isLocalRing

theorem trace_app_eq_sum [IsLocalRing W] (Φ : X ⟶ X) (m : ℕ) :
    LinearMap.trace W _ (Φ.app (op ⦋m⦌)).hom = ∑ j ∈ Finset.range (m + 1),
      (m.choose j : W) * LinearMap.trace W _ (((normalizedMooreComplex _).map Φ).f j).hom := by
  have : ∀ n, Module.Free W ((doldKanSplitting X).N n) := fun n => normalized_free X n
  have : ∀ n, Module.Finite W ((doldKanSplitting X).N n) := fun n => normalized_finite X n
  have h := trace_app_eq_sum_of_splitting (doldKanSplitting X) Φ (fun n => ((normalizedMooreComplex _).map Φ).f n)
    (doldKanSplitting_ι_comp X Φ) (op ⦋m⦌)
  rw [h]
  refine (sum_indexSet m (fun j => LinearMap.trace W ((doldKanSplitting X).N j)
    (((normalizedMooreComplex _).map Φ).f j).hom)).trans ?_
  simp only [nsmul_eq_mul]
  rfl

end Main

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
