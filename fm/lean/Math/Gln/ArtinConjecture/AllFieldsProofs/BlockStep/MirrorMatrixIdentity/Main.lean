import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.MirrorMatrixIdentity
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

variable {A : Type} [CommRing A] {X Y Z : Cx A} {n : ℤ}

theorem mem_cyc {i : ℤ} {x : X.X i} : x ∈ cyc X (⊥ : Ideal A) i ↔ dif X i (i + 1) x = 0 := by simp [cyc]

theorem mem_boundaries_bot_iff₂ {i : ℤ} {x : X.X i} : x ∈ boundary₂ X (⊥ : Ideal A) i ↔ ∃ y, dif X (i - 1) i y = x := by simp [boundary₂]

theorem chainMap_comm_differential {f : Mat X Y} (h : IsChainMapMod (⊥ : Ideal A) n f) (i i' j j' : ℤ) (e : i + n = j ∧ i + 1 = i' ∧ j + 1 = j') (x : X.X i) :
    f i' j' (dif X i i' x) = n.negOnePow • dif Y j j' (f i j x) := by
  have := h.entry i i' j j' e
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at this
  simpa using LinearMap.congr_fun this x

theorem chainMap_mem_cycles {f : Mat X Y} (h : IsChainMapMod (⊥ : Ideal A) n f) {i j : ℤ} (e : i + n = j) {x : X.X i} (hx : x ∈ cyc X (⊥ : Ideal A) i) :
    f i j x ∈ cyc Y (⊥ : Ideal A) j := by
  have := chainMap_comm_differential h i (i + 1) j (j + 1) ⟨e, rfl, rfl⟩ x
  rw [mem_cyc.1 hx, map_zero, eq_comm, smul_eq_zero_iff_eq] at this
  exact mem_cyc.2 this

theorem apply_mem_boundaries_of_isCh {f : Mat X Y} (h : IsChainMapMod (⊥ : Ideal A) n f) {i j : ℤ} (e : i + n = j) {x : X.X i} (hx : x ∈ boundary₂ X (⊥ : Ideal A) i) :
    f i j x ∈ boundary₂ Y (⊥ : Ideal A) j := by
  obtain ⟨y, rfl⟩ := mem_boundaries_bot_iff₂.1 hx
  rw [chainMap_comm_differential h (i - 1) i (j - 1) j ⟨by omega, by omega, by omega⟩ y]
  exact mem_boundaries_bot_iff₂.2 ⟨n.negOnePow • f (i - 1) (j - 1) y, map_zsmul_unit _ _ _⟩
where
  map_zsmul_unit {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (F : M →ₗ[A] N) (u : ℤˣ) (y : M) :
      F (u • y) = u • F y := by simp [Units.smul_def]

theorem hom_cyc (f : X ⟶ Y) {i : ℤ} {x : X.X i} (hx : x ∈ cyc X (⊥ : Ideal A) i) : (f.f i).hom x ∈ cyc Y (⊥ : Ideal A) i := by
  simpa using chainMap_mem_cycles (isCh_zero_mat f) (add_zero i) hx

theorem hom_mem_boundaries₂ (f : X ⟶ Y) {i : ℤ} {x : X.X i} (hx : x ∈ boundary₂ X (⊥ : Ideal A) i) : (f.f i).hom x ∈ boundary₂ Y (⊥ : Ideal A) i := by
  simpa using apply_mem_boundaries_of_isCh (isCh_zero_mat f) (add_zero i) hx

theorem nulls_cyc {i j : ℤ} {φ : X.X i →ₗ[A] Y.X j} (h : φ ∈ nulls X Y (⊥ : Ideal A) i j) {x : X.X i}
    (hx : x ∈ cyc X (⊥ : Ideal A) i) : φ x ∈ boundary₂ Y (⊥ : Ideal A) j := by
  obtain ⟨a, b, h⟩ := h
  rw [Submodule.bot_smul, Submodule.mem_bot] at h
  refine mem_boundaries_bot_iff₂.2 ⟨a x, ?_⟩
  have h' := LinearMap.congr_fun h x
  simp [mem_cyc.1 hx, sub_eq_zero] at h'
  exact h'.symm

theorem inter_prod {α : Type} {𝔟 : Ideal A} {f : Mat X Y} (a : α → End X) (b : α → End Y) (h : ∀ ν, Inter 𝔟 n f (a ν) (b ν)) :
    ∀ l : List α, Inter 𝔟 n f (l.map a).prod (l.map b).prod
  | [] => Inter.one
  | ν :: l => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (inter_prod a b h l).mul (h ν)

theorem prod_smul {α : Type} (t : A) (a : α → End X) (l : List α) :
    (l.map fun ν => t • a ν).prod = t ^ l.length • (l.map a).prod := by
  induction l with
  | nil => simp
  | cons ν l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, ih]
    simp only [End.mul_def]
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ]

theorem smul_hom (t : A) (u : End X) (i : ℤ) (z : X.X i) : ((t • u).f i).hom z = t • (u.f i).hom z := rfl

theorem exists_cycle_sub_map_mem_boundaries {f : X ⟶ Y} {p : Y ⟶ Z} (sp : IsSplit f p) {k : ℤ} {w : Y.X k} (hw : w ∈ cyc Y (⊥ : Ideal A) k)
    (h : (p.f k).hom w ∈ boundary₂ Z (⊥ : Ideal A) k) : ∃ β ∈ cyc X (⊥ : Ideal A) k, w - (f.f k).hom β ∈ boundary₂ Y (⊥ : Ideal A) k := by
  obtain ⟨y, hy⟩ := mem_boundaries_bot_iff₂.1 h
  obtain ⟨r₀, s₀, -, hs₀, -⟩ := sp.2 (k - 1)
  obtain ⟨r, s, -, -, hrs⟩ := sp.2 k
  obtain ⟨r₁, s₁, hr₁, -, -⟩ := sp.2 (k + 1)
  have e₀ : (p.f (k - 1)).hom (s₀.hom y) = y := congr($(hs₀).hom y)
  set w' := w - dif Y (k - 1) k (s₀.hom y) with hw'
  have pw : (p.f k).hom w' = 0 := by
    have := hom_dif p (k - 1) k (s₀.hom y)
    simp only [hw', map_sub]
    rw [this, e₀, hy, sub_self]
  have e : (f.f k).hom (r.hom w') = w' := by
    have := congr($(hrs).hom w')
    simpa [pw] using this
  refine ⟨r.hom w', mem_cyc.2 ?_, mem_boundaries_bot_iff₂.2 ⟨s₀.hom y, ?_⟩⟩
  · have d := hom_dif f k (k + 1) (r.hom w')
    have d' : dif Y k (k + 1) w' = 0 := by simp [hw', mem_cyc.1 hw]
    rw [e, d'] at d
    have := congr($(hr₁).hom (dif X k (k + 1) (r.hom w')))
    simpa [d] using this.symm
  · rw [e, hw']; abel

def others {r : ℕ} (a : Fin (r + 1)) : List (Cap r) := (List.ofFn a.succAbove).map some

theorem deg_others {r : ℕ} (a : Fin (r + 1)) : deg (others a) = r := by rw [others, deg_map_some, List.length_ofFn]

theorem alt_others {r : ℕ} (a b : Fin (r + 1)) (h : b ≠ a) : alt (some b :: others a) = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin (r + 1))) (j := j.succ) (Fin.succ_ne_zero j).symm ?_
  funext x
  simp [others]

theorem alt_sq {r : ℕ} (a : Fin (r + 1)) : alt (some a :: others a) * alt (some a :: others a) = 1 := by
  have inj : Function.Injective (Fin.cons a a.succAbove : Fin (r + 1) → Fin (r + 1)) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => Fin.succAbove_ne a j hj, Fin.succAbove_right_injective⟩
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective _ ⟨inj, Finite.injective_iff_surjective.1 inj⟩
  have e : alt (some a :: others a) = Matrix.det (σ.permMatrix ℤ) := by
    refine congrArg Matrix.det (Matrix.ext fun i x => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [others, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm,
        show ∀ i, σ i = (Fin.cons a a.succAbove : Fin (r + 1) → Fin (r + 1)) i from fun _ => rfl]
  rw [e, Matrix.det_permutation, Int.cast_id, ← Units.val_mul, Int.units_mul_self, Units.val_one]

section Degree
variable {ι : Type} {r p : ℕ} {g : ℤ} {S : BoundarySequence A} {Φ : Maps r S} {Zm : S.E ⟶ S.E} {dZ : Fin (r + 1) → (S.E ⟶ S.E)}
  {op : ι → S.SequenceOperator}

abbrev opE (op : ι → S.SequenceOperator) (x : List ι) : End S.E := (x.map fun ν => (op ν).E).prod
abbrev opB (op : ι → S.SequenceOperator) (x : List ι) : End S.B := (x.map fun ν => (op ν).B).prod
abbrev opW (op : ι → S.SequenceOperator) (x : List ι) : End S.W := (x.map fun ν => (op ν).W).prod
abbrev opX (op : ι → S.SequenceOperator) (x : List ι) : End S.X := (x.map fun ν => (op ν).X).prod

theorem op_incl (op : ι → S.SequenceOperator) : ∀ x, opB op x ≫ S.incl = S.incl ≫ opW op x
  | [] => by simp [opB, opW]
  | ν :: x => by
    simp only [opB, opW, List.map_cons, List.prod_cons, End.mul_def]
    rw [Category.assoc, (op ν).incl, ← Category.assoc, op_incl op x, Category.assoc]

theorem op_proj (op : ι → S.SequenceOperator) : ∀ x, opW op x ≫ S.proj = S.proj ≫ opX op x
  | [] => by simp [opX, opW]
  | ν :: x => by
    simp only [opX, opW, List.map_cons, List.prod_cons, End.mul_def]
    rw [Category.assoc, (op ν).proj, ← Category.assoc, op_proj op x, Category.assoc]

theorem degree (core : Φ.Core p (⊥ : Ideal A) g Zm dZ op .univ) (hp : 1 < p)
    (mirror : ∀ η, deg η = r → Null (⊥ : Ideal A) 0
      (Φ.Θ ∘[-g] (word Φ.capW η ∘[-g - r] Φ.m) - ∑ a, alt (some a :: η) • mat (dZ a)))
    (c : Fin (r + 1) → A) (i : ℤ) :
    ∃ q : List ι → (S.E.X i →ₗ[A] S.E.X i),
      (∀ x, ∀ z ∈ cyc S.E (⊥ : Ideal A) i, q x z ∈ cyc S.E (⊥ : Ideal A) i) ∧
      (∀ x, ∀ z ∈ boundary₂ S.E (⊥ : Ideal A) i, q x z ∈ boundary₂ S.E (⊥ : Ideal A) i) ∧
      (∀ x, p - 1 ∣ x.length → ∀ z ∈ cyc S.E (⊥ : Ideal A) i, ∃ u ∈ cyc S.E (⊥ : Ideal A) i,
        q x z - ((∑ a, c a • dZ a).f i).hom (((opE op x).f i).hom z) - (Zm.f i).hom u ∈ boundary₂ S.E (⊥ : Ideal A) i) ∧
      ∀ y, ∀ z ∈ cyc S.E (⊥ : Ideal A) i, ∃ u ∈ cyc S.E (⊥ : Ideal A) i, ∀ x, p - 1 ∣ x.length →
        q x (((opE op y).f i).hom ((Zm.f i).hom z)) - (Zm.f i).hom (((opE op x).f i).hom u) ∈ boundary₂ S.E (⊥ : Ideal A) i := by
  obtain ⟨k, hk⟩ : ∃ k, i + (-g - r) = k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, k + (r : ℤ) = l := ⟨_, rfl⟩
  have hl' : i + -g = l := by omega
  have hlg : l + g = i := by omega
  have root : ∀ b, Φ.c b ^ (p - 1) = 1 := fun b => sub_eq_zero.1 (Ideal.mem_bot.1 (core.root b))
  have one : ∀ b (x : List ι), p - 1 ∣ x.length → Φ.c b ^ x.length = 1 := fun b x ⟨t, ht⟩ => by
    rw [ht, pow_mul, root, one_pow]
  have unit : ∀ b, IsUnit (Φ.c b) := fun b => .of_pow_eq_one (root b) (by omega)
  have iaug : ∀ x, Inter ⊥ g Φ.aug (opB op x) (Φ.c false ^ x.length • opE op x) := fun x => by
    rw [← prod_smul]; exact inter_prod _ _ core.op_aug x
  have ii₀ : ∀ x, Inter ⊥ (-g - r) Φ.i₀ (Φ.c true ^ x.length • opE op x) (opX op x) := fun x => by
    rw [← prod_smul]; exact inter_prod _ _ (fun ν => core.op_i₀ ν trivial) x
  have iword : ∀ η x, Inter ⊥ (deg η) (word Φ.capB η) (opB op x) (opB op x) := fun η x =>
    inter_prod _ _ (fun ν => null_word (fun d => (core.cap_isChainMap d).1) (fun d => (core.cap_isChainMap d).1) (core.op_capB ν) η) x
  let s : Fin (r + 1) → A := fun a => c a * (alt (some a :: others a) : A)
  let T : S.W.X k →ₗ[A] S.E.X i := ∑ a, s a • Φ.Θ l i ∘ₗ word Φ.capW (others a) k l
  let P : S.B.X k →ₗ[A] S.E.X i := ∑ a, s a • Φ.aug l i ∘ₗ word Φ.capB (others a) k l
  have chW : ∀ a, IsChainMapMod ⊥ r (word Φ.capW (others a)) := fun a => deg_others a ▸ isCh_deg_word (fun d => (core.cap_isChainMap d).2.1) _
  have chB : ∀ a, IsChainMapMod ⊥ r (word Φ.capB (others a)) := fun a => deg_others a ▸ isCh_deg_word (fun d => (core.cap_isChainMap d).1) _
  have T_cyc : ∀ w ∈ cyc S.W (⊥ : Ideal A) k, T w ∈ cyc S.E (⊥ : Ideal A) i := fun w hw => by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (chainMap_mem_cycles core.Theta_isChainMap hlg (chainMap_mem_cycles (chW a) hl hw))
  have T_boundary₂ : ∀ w ∈ boundary₂ S.W (⊥ : Ideal A) k, T w ∈ boundary₂ S.E (⊥ : Ideal A) i := fun w hw => by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (apply_mem_boundaries_of_isCh core.Theta_isChainMap hlg (apply_mem_boundaries_of_isCh (chW a) hl hw))
  have P_cyc : ∀ v ∈ cyc S.B (⊥ : Ideal A) k, P v ∈ cyc S.E (⊥ : Ideal A) i := fun v hv => by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (chainMap_mem_cycles core.augmentation_compatibility hlg (chainMap_mem_cycles (chB a) hl hv))
  have T_incl : ∀ v ∈ cyc S.B (⊥ : Ideal A) k, T ((S.incl.f k).hom v) - (Zm.f i).hom (P v) ∈ boundary₂ S.E (⊥ : Ideal A) i := fun v hv => by
    simp only [T, P, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, ← Finset.sum_sub_distrib,
      ← smul_sub]
    refine sum_mem fun a _ => Submodule.smul_mem _ _ ?_
    have h₁ := nulls_cyc ((null_word (fun d => (core.cap_isChainMap d).1) (fun d => (core.cap_isChainMap d).2.1) core.cap_incl (others a)).entry k l
      (by rw [deg_others]; exact hl)) hv
    simp only [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ (show k + deg (others a) = l by rw [deg_others]; exact hl),
      LinearMap.sub_apply, LinearMap.comp_apply] at h₁
    have h₂ := nulls_cyc (core.Θ_incl.entry l i hlg) (chainMap_mem_cycles (chB a) hl hv)
    simp only [Pi.sub_apply, comp_mat_at, mat_comp_at _ _ hlg, LinearMap.sub_apply, LinearMap.comp_apply] at h₂
    have h₃ := add_mem (apply_mem_boundaries_of_isCh core.Theta_isChainMap hlg h₁) h₂
    rw [map_sub, sub_add_sub_cancel] at h₃
    exact h₃
  have P_op : ∀ x, p - 1 ∣ x.length → ∀ v ∈ cyc S.B (⊥ : Ideal A) k,
      P (((opB op x).f k).hom v) - ((opE op x).f i).hom (P v) ∈ boundary₂ S.E (⊥ : Ideal A) i := fun x hx v hv => by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul, ← Finset.sum_sub_distrib,
      ← smul_sub]
    refine sum_mem fun a _ => Submodule.smul_mem _ _ ?_
    have h₁ := nulls_cyc ((iword (others a) x).entry k l (by rw [deg_others]; exact hl)) hv
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h₁
    have h₂ := nulls_cyc ((iaug x).entry l i hlg) (chainMap_mem_cycles (chB a) hl hv)
    rw [one false x hx, one_smul] at h₂
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h₂
    have h₃ := add_mem (apply_mem_boundaries_of_isCh core.augmentation_compatibility hlg h₁) h₂
    rw [map_sub, sub_add_sub_cancel] at h₃
    exact h₃
  have T_m : ∀ z ∈ cyc S.E (⊥ : Ideal A) i, T (Φ.m i k z) - ((∑ a, c a • dZ a).f i).hom z ∈ boundary₂ S.E (⊥ : Ideal A) i := fun z hz => by
    have key : ∀ a, Φ.Θ l i (word Φ.capW (others a) k l (Φ.m i k z)) - (alt (some a :: others a) : A) • ((dZ a).f i).hom z
        ∈ boundary₂ S.E (⊥ : Ideal A) i := fun a => by
      have h := nulls_cyc ((mirror _ (deg_others a)).entry i i (add_zero i)) hz
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [alt_others a b hb, zero_smul]) (fun h => absurd (Finset.mem_univ a) h)] at h
      simp only [Pi.sub_apply, Pi.smul_apply, mat_same, LinearMap.sub_apply, LinearMap.smul_apply] at h
      rw [comp_at _ _ l i hl', comp_at _ _ k l hk, ← Int.cast_smul_eq_zsmul A] at h
      exact h
    have h := sum_mem (t := Finset.univ) fun a _ => Submodule.smul_mem _ (s a) (key a)
    convert h using 1
    simp only [T, s, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sub, Finset.sum_sub_distrib, smul_smul]
    congr 1
    rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Int.cast_mul, alt_sq, Int.cast_one, mul_one]
    simp
  have pm : ∀ z ∈ cyc S.E (⊥ : Ideal A) i, (S.proj.f k).hom (Φ.m i k z) - Φ.i₀ i k z ∈ boundary₂ S.X (⊥ : Ideal A) k := fun z hz => by
    have h := nulls_cyc (core.proj_m.entry i k hk) hz
    simpa [mat_comp_at _ _ hk] using h
  have i₀_op : ∀ (x : List ι), ∀ z ∈ cyc S.E (⊥ : Ideal A) i,
      Φ.c true ^ x.length • Φ.i₀ i k (((opE op x).f i).hom z) - ((opX op x).f k).hom (Φ.i₀ i k z) ∈ boundary₂ S.X (⊥ : Ideal A) k := fun x z hz => by
    have h := nulls_cyc ((ii₀ x).entry i k hk) hz
    simpa [smul_hom] using h
  refine ⟨fun x => T ∘ₗ ((opW op x).f k).hom ∘ₗ Φ.m i k, fun x z hz => T_cyc _ (hom_cyc _ (chainMap_mem_cycles core.m_isChainMap hk hz)),
    fun x z hz => T_boundary₂ _ (hom_mem_boundaries₂ _ (apply_mem_boundaries_of_isCh core.m_isChainMap hk hz)), fun x hx z hz => ?_, fun y z hz => ?_⟩
  · have hXz := hom_cyc (opE op x) hz
    have hw : ((opW op x).f k).hom (Φ.m i k z) - Φ.m i k (((opE op x).f i).hom z) ∈ cyc S.W (⊥ : Ideal A) k :=
      sub_mem (hom_cyc _ (chainMap_mem_cycles core.m_isChainMap hk hz)) (chainMap_mem_cycles core.m_isChainMap hk hXz)
    have h₁ := hom_mem_boundaries₂ (opX op x) (pm z hz)
    have h₂ := i₀_op x z hz
    rw [one true x hx, one_smul] at h₂
    have h₃ := sub_mem (sub_mem h₁ (pm _ hXz)) h₂
    have e : (S.proj.f k).hom (((opW op x).f k).hom (Φ.m i k z)) = ((opX op x).f k).hom ((S.proj.f k).hom (Φ.m i k z)) :=
      congr(($(op_proj op x).f k).hom (Φ.m i k z))
    have hd : (S.proj.f k).hom (((opW op x).f k).hom (Φ.m i k z) - Φ.m i k (((opE op x).f i).hom z)) ∈ boundary₂ S.X (⊥ : Ideal A) k := by
      rw [map_sub, e]; convert h₃ using 1; rw [map_sub]; abel
    obtain ⟨v, hv, hv'⟩ := exists_cycle_sub_map_mem_boundaries core.split hw hd
    refine ⟨P v, P_cyc v hv, ?_⟩
    convert add_mem (add_mem (T_boundary₂ _ hv') (T_incl v hv)) (T_m _ hXz) using 1
    simp only [LinearMap.comp_apply, map_sub]
    abel
  · have hZz := hom_cyc Zm hz
    have hYZ := hom_cyc (opE op y) hZz
    have h₁ := i₀_op y _ hZz
    have h₂ := hom_mem_boundaries₂ (opX op y) (nulls_cyc (core.i₀_Z.entry i k hk) hz)
    simp only [comp_mat_at, LinearMap.comp_apply] at h₂
    obtain ⟨u, hu⟩ := (unit true).pow y.length
    have h₄ := Submodule.smul_mem _ (↑u⁻¹ : A) (add_mem h₁ h₂)
    rw [sub_add_cancel, ← hu, smul_smul, Units.inv_mul, one_smul] at h₄
    have hd := add_mem (pm _ hYZ) h₄
    rw [sub_add_cancel] at hd
    obtain ⟨v, hv, hv'⟩ := exists_cycle_sub_map_mem_boundaries core.split (chainMap_mem_cycles core.m_isChainMap hk hYZ) hd
    refine ⟨P v, P_cyc v hv, fun x hx => ?_⟩
    have e : ((opW op x).f k).hom ((S.incl.f k).hom v) = (S.incl.f k).hom (((opB op x).f k).hom v) :=
      (congr(($(op_incl op x).f k).hom v)).symm
    convert add_mem (add_mem (T_boundary₂ _ (hom_mem_boundaries₂ (opW op x) hv')) (T_incl _ (hom_cyc (opB op x) hv)))
      (hom_mem_boundaries₂ Zm (P_op x hx v hv)) using 1
    simp only [LinearMap.comp_apply, map_sub, e]
    abel

end Degree

theorem exists_mul {κ : Type} {h : ℕ} (D K : κ → Matrix (Fin h) (Fin h) A) (H : ∀ v, ∃ u, ∀ x, (D x).mulVec v = (K x).mulVec u) :
    ∃ b, ∀ x, D x = K x * b := by
  choose u hu using fun j => H (Pi.single j 1)
  refine ⟨.of fun i j => u j i, fun x => Matrix.ext fun i j => ?_⟩
  have := congrFun (hu j x) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using this

section Matrices
variable {E : Cx A} {h : ℕ} (e : DirectSum ℤ (fun i => cyc E (⊥ : Ideal A) i) →ₗ[A] Fin h → A)

def cls (i : ℤ) : cyc E (⊥ : Ideal A) i →ₗ[A] Fin h → A := e ∘ₗ DirectSum.lof A ℤ (fun i => cyc E (⊥ : Ideal A) i) i

variable {e} (su : Function.Surjective e) (ker : ∀ v, e v = 0 ↔ ∀ i, (v i).1 ∈ boundary₂ E (⊥ : Ideal A) i)

include su in
theorem cls_le (N : Submodule A (Fin h → A)) (H : ∀ i z, cls e i z ∈ N) (v : Fin h → A) : v ∈ N := by
  obtain ⟨t, rfl⟩ := su v
  induction t using DirectSum.induction_on with
  | zero => simp
  | of i z => exact H i z
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

include ker in
theorem cls_zero {i : ℤ} (z : cyc E (⊥ : Ideal A) i) (hz : z.1 ∈ boundary₂ E (⊥ : Ideal A) i) : cls e i z = 0 := by
  refine (ker _).2 fun j => ?_
  rcases eq_or_ne i j with rfl | hj
  · simpa using hz
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj.symm]

variable {m : (E ⟶ E) → Matrix (Fin h) (Fin h) A}
  (hm : ∀ (u : E ⟶ E) (v w : DirectSum ℤ fun i => cyc E (⊥ : Ideal A) i), (∀ i, (w i).1 = (u.f i).hom (v i).1) → e w = (m u).mulVec (e v))

include hm in
theorem cls_map (u : E ⟶ E) {i : ℤ} (z : cyc E (⊥ : Ideal A) i) :
    (m u).mulVec (cls e i z) = cls e i ⟨(u.f i).hom z.1, hom_cyc u z.2⟩ := by
  refine (hm u _ _ fun j => ?_).symm
  rcases eq_or_ne i j with rfl | hj
  · simp
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj.symm]

include su in
theorem mat_ext {M N : Matrix (Fin h) (Fin h) A} (H : ∀ i z, M.mulVec (cls e i z) = N.mulVec (cls e i z)) : M = N :=
  Matrix.ext_iff_mulVec.2 fun v => cls_le su (LinearMap.eqLocus M.mulVecLin N.mulVecLin) H v

include su hm in
theorem m_mul (u v : End E) : m (u * v) = m u * m v :=
  mat_ext su fun i z => by simp [← Matrix.mulVec_mulVec, cls_map hm, End.mul_def]

include su hm in
theorem m_one : m (1 : End E) = 1 :=
  mat_ext su fun i z => by simp [cls_map hm]

include su hm in
theorem m_prod {α : Type} (a : α → End E) : ∀ l : List α, m (l.map a).prod = (l.map fun ν => m (a ν)).prod
  | [] => by simpa using m_one su hm
  | ν :: l => by rw [List.map_cons, List.prod_cons, m_mul su hm, m_prod a l, List.map_cons, List.prod_cons]

include su hm in
theorem m_sum {α : Type} [Fintype α] (c : α → A) (u : α → (E ⟶ E)) : m (∑ a, c a • u a) = ∑ a, c a • m (u a) := by
  refine mat_ext su fun i z => ?_
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, cls_map hm, ← map_smul, ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  simp

include su ker in
theorem exists_matrix (q : ∀ i, E.X i →ₗ[A] E.X i) (hc : ∀ i, ∀ z ∈ cyc E (⊥ : Ideal A) i, q i z ∈ cyc E (⊥ : Ideal A) i)
    (hb : ∀ i, ∀ z ∈ boundary₂ E (⊥ : Ideal A) i, q i z ∈ boundary₂ E (⊥ : Ideal A) i) :
    ∃ M : Matrix (Fin h) (Fin h) A, ∀ i z, M.mulVec (cls e i z) = cls e i ⟨q i z.1, hc i z.1 z.2⟩ := by
  classical
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property e (LinearMap.id : (Fin h → A) →ₗ[A] _) su
  let qT : DirectSum ℤ (fun i => cyc E (⊥ : Ideal A) i) →ₗ[A] Fin h → A :=
    DirectSum.toModule A ℤ _ fun i => cls e i ∘ₗ (q i).restrict (hc i)
  have z₀ : ∀ t, e t = 0 → qT t = 0 := fun t ht => by
    rw [← DirectSum.sum_support_of t, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← DirectSum.lof_eq_of A, DirectSum.toModule_lof]
    exact cls_zero ker _ (hb i _ ((ker t).1 ht i))
  refine ⟨LinearMap.toMatrix' (qT ∘ₗ sec), fun i z => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  have h0 : qT (sec (cls e i z) - DirectSum.lof A ℤ (fun i => cyc E (⊥ : Ideal A) i) i z) = 0 := z₀ _ (by
    rw [map_sub, ← LinearMap.comp_apply e sec, hsec]; exact sub_self _)
  rw [map_sub, sub_eq_zero, DirectSum.toModule_lof] at h0
  exact h0

end Matrices

theorem matrices {ι : Type} {r p : ℕ} {g : ℤ} {S : BoundarySequence A} {Φ : Maps r S} {Zm : S.E ⟶ S.E} {dZ : Fin (r + 1) → (S.E ⟶ S.E)}
    {op : ι → S.SequenceOperator} (core : Φ.Core p (⊥ : Ideal A) g Zm dZ op .univ) (hp : 1 < p)
    (mirror : ∀ η, deg η = r → Null (⊥ : Ideal A) 0
      (Φ.Θ ∘[-g] (word Φ.capW η ∘[-g - r] Φ.m) - ∑ a, alt (some a :: η) • mat (dZ a)))
    {h : ℕ} (e : DirectSum ℤ (fun i => cyc S.E (⊥ : Ideal A) i) →ₗ[A] Fin h → A) (su : Function.Surjective e)
    (ker : ∀ v, e v = 0 ↔ ∀ i, (v i).1 ∈ boundary₂ S.E (⊥ : Ideal A) i)
    (m : (S.E ⟶ S.E) → Matrix (Fin h) (Fin h) A)
    (hm : ∀ (u : S.E ⟶ S.E) (v w : DirectSum ℤ fun i => cyc S.E (⊥ : Ideal A) i),
      (∀ i, (w i).1 = (u.f i).hom (v i).1) → e w = (m u).mulVec (e v))
    (c : Fin (r + 1) → A) : ∃ a b : List ι → Matrix (Fin h) (Fin h) A, ∀ x y, p - 1 ∣ x.length →
      ((∑ k, c k • m (dZ k)) * (x.map fun ν => m (op ν).E).prod + m Zm * a x) * (y.map fun ν => m (op ν).E).prod * m Zm
        = m Zm * (x.map fun ν => m (op ν).E).prod * b y := by
  classical
  choose q qc qb qa qy using degree core hp mirror c
  choose M hM using fun x => exists_matrix su ker (fun i => q i x) (fun i => qc i x) (fun i => qb i x)
  have hA : ∀ x : List ι, ∃ a, p - 1 ∣ x.length →
      M x = (∑ k, c k • m (dZ k)) * (x.map fun ν => m (op ν).E).prod + m Zm * a := fun x => by
    rcases em (p - 1 ∣ x.length) with hx | hx
    swap
    · exact ⟨0, fun hh => absurd hh hx⟩
    let D := M x - (∑ k, c k • m (dZ k)) * (x.map fun ν => m (op ν).E).prod
    have H : ∀ v, ∃ u, D.mulVec v = (m Zm).mulVec u := fun v => by
      have := cls_le su ((LinearMap.range (m Zm).mulVecLin).comap D.mulVecLin) (fun i z => ?_) v
      · obtain ⟨u, hu⟩ := this; exact ⟨u, hu.symm⟩
      obtain ⟨u, hu, hu'⟩ := qa i x hx z.1 z.2
      refine ⟨cls e i ⟨u, hu⟩, ?_⟩
      simp only [Matrix.mulVecLin_apply, D, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← m_sum su hm, ← m_prod su hm,
        cls_map hm, hM, ← map_sub]
      rw [eq_comm, ← sub_eq_zero, ← map_sub]
      exact cls_zero ker _ hu'
    obtain ⟨a, ha⟩ := exists_mul (κ := Unit) (fun _ => D) (fun _ => m Zm) fun v => (H v).imp fun u hu _ => hu
    exact ⟨a, fun _ => by rw [← ha ()]; exact (add_sub_cancel _ _).symm⟩
  choose a ha using hA
  have hB : ∀ y : List ι, ∃ b, ∀ x : {x : List ι // p - 1 ∣ x.length},
      M x.1 * (y.map fun ν => m (op ν).E).prod * m Zm = m Zm * (x.1.map fun ν => m (op ν).E).prod * b := fun y => by
    refine exists_mul _ _ fun v => ?_
    let G : (Fin h → A) →ₗ[A] ({x : List ι // p - 1 ∣ x.length} → Fin h → A) :=
      LinearMap.pi fun x => (M x.1 * (y.map fun ν => m (op ν).E).prod * m Zm).mulVecLin
    let K : (Fin h → A) →ₗ[A] ({x : List ι // p - 1 ∣ x.length} → Fin h → A) :=
      LinearMap.pi fun x => (m Zm * (x.1.map fun ν => m (op ν).E).prod).mulVecLin
    suffices H : ∀ i z, cls e i z ∈ (LinearMap.range K).comap G by
      obtain ⟨u, hu⟩ := cls_le su ((LinearMap.range K).comap G) H v
      exact ⟨u, fun x => (congrFun hu x).symm⟩
    intro i z
    obtain ⟨u, hu, hu'⟩ := qy i y z.1 z.2
    refine ⟨cls e i ⟨u, hu⟩, funext fun x => ?_⟩
    simp only [G, K, LinearMap.pi_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← m_prod su hm, cls_map hm, hM]
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact cls_zero ker _ (hu' x.1 x.2)
  choose b hb using hB
  exact ⟨a, b, fun x y hx => by rw [← ha x hx]; exact hb y ⟨x, hx⟩⟩

end ArtinAllFieldsProofs.MirrorMatrixIdentity
