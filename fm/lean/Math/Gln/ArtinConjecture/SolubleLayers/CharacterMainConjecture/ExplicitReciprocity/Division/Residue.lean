import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.GeometricDecay
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Wiebe
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Div
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι κ σ τ X Y : Type} [Fintype ι] [Fintype κ]
  {D : Disc p ι X} {g g' k k' : X → ℂ_[p]} {P Q f : ι → X → ℂ_[p]} {α β : M p ι} {A A' B : Matrix ι ι (X → ℂ_[p])}

theorem ideal_trans [Fintype σ] {P : σ → X → ℂ_[p]} {f : τ → X → ℂ_[p]} (h : ∀ i, g * P i ∈ D.ideal f) (h' : g' ∈ D.ideal P) :
    g * g' ∈ D.ideal f := by
  obtain ⟨q, hq, rfl⟩ := mem_ideal.1 h'
  rw [Finset.mul_sum]
  exact sum_mem fun i _ => by rw [mul_left_comm]; exact ideal_mul (hq i) (h i)

theorem ideal_le {P : σ → X → ℂ_[p]} {f : τ → X → ℂ_[p]} (h : ∀ i, P i ∈ D.ideal f) : D.ideal P ≤ D.ideal f :=
  Submodule.span_le.2 (Set.range_subset_iff.2 h)

theorem ideal_inl {P : σ → X → ℂ_[p]} (f : τ → X → ℂ_[p]) (h : g ∈ D.ideal P) : g ∈ D.ideal (Sum.elim P f) :=
  ideal_le (P := P) (fun i => ideal_gen (f := Sum.elim P f) (.inl i)) h
theorem ideal_inr (P : σ → X → ℂ_[p]) {f : τ → X → ℂ_[p]} (h : g ∈ D.ideal f) : g ∈ D.ideal (Sum.elim P f) :=
  ideal_le (P := f) (fun i => ideal_gen (f := Sum.elim P f) (.inr i)) h

theorem cut_hol (hP : D.IsSys P) (h : k - 1 ∈ D.ideal P) : k ∈ D.hol := by
  simpa using add_mem (hol_of_ideal (sys_hol hP) h) (one_mem _)

variable (D) in
structure Cut (f P : ι → X → ℂ_[p]) (k : X → ℂ_[p]) (A : Matrix ι ι (X → ℂ_[p])) : Prop where
  sys : D.IsSys P
  hol : k ∈ D.hol
  mat : ∀ i j, A i j ∈ D.hol
  eq : ∀ i, k * P i = A.mulVec f i

theorem mat_mul (hA : ∀ i j, A i j ∈ D.hol) (hB : ∀ i j, B i j ∈ D.hol) (i j : ι) : (A * B) i j ∈ D.hol := by
  rw [Matrix.mul_apply]; exact sum_mem fun _ _ => mul_mem (hA _ _) (hB _ _)

theorem Cut.refine (h : Cut D f P k A) (hB : ∀ i j, B i j ∈ D.int) (hS : D.IsSys (B.mulVec P)) :
    Cut D f (B.mulVec P) k (B * A) :=
  ⟨hS, h.hol, mat_mul (fun i j => mem_hol (hB i j)) h.mat, fun i => by
    rw [← Matrix.mulVec_mulVec, ← show k • P = A.mulVec f from funext h.eq, Matrix.mulVec_smul]; rfl⟩

variable [DecidableEq ι] [DecidableEq κ]

theorem transform (hP : D.IsSys P) (hB : ∀ i j, B i j ∈ D.int) (hS : D.IsSys (B.mulVec P)) (hg : g ∈ D.hol) :
    D.mul g (D.inv P) = D.mul (g * B.det) (D.inv (B.mulVec P)) := by
  rw [(dec_inv hS).mul_mul hg (mem_hol (det_mem hB)), ← inv_eq_mul_det hP.1 hB hS]

theorem transform_sq (hP : D.IsSys P) (hg : g ∈ D.hol) :
    D.mul g (D.inv P) = D.mul (g * ∏ i, P i) (D.inv fun i => P i ^ 2) := by
  have e : (Matrix.diagonal P).mulVec P = fun i => P i ^ 2 := funext fun i => by rw [Matrix.mulVec_diagonal, sq]
  rw [transform (B := .diagonal P) hP (fun i j => by by_cases e : i = j <;> simp [e, hP.1]) (e ▸ hP.pow fun _ => 2) hg, e,
    Matrix.det_diagonal]

omit [DecidableEq ι] in
theorem mem_span {f : ι → D.hol} {g : D.hol} : g ∈ Ideal.span (Set.range f) ↔ g.1 ∈ D.ideal fun i => (f i).1 := by
  rw [Ideal.mem_span_range_iff_exists_fun, ideal, Submodule.mem_span_range_iff_exists_fun]
  simp [Subtype.ext_iff, Subring.smul_def]

theorem Cut.unique_same (h : Cut D f P k A) (h' : Cut D f P k' A') (hf : ∀ i, f i ∈ D.hol) (hg : g ∈ D.hol)
    (e : g * (k - 1) ∈ D.ideal f) (e' : g * (k' - 1) ∈ D.ideal f) :
    D.mul (g * A.det) (D.inv P) = D.mul (g * A'.det) (D.inv P) := by
  obtain ⟨B, hB, hv⟩ := exists_lift h.mat
  obtain ⟨B', hB', hv'⟩ := exists_lift h'.mat
  have := res_unique (S := D.hol) (Q := fun i => ⟨P i, sys_hol h.sys i⟩) (f := fun i => ⟨f i, hf i⟩) (A := B) (A' := B')
    (g := ⟨g, hg⟩) (h := ⟨k, h.hol⟩) (h' := ⟨k', h'.hol⟩) (funext fun i => Subtype.ext ((hv _ i).trans (h.eq i).symm))
    (funext fun i => Subtype.ext ((hv' _ i).trans (h'.eq i).symm)) (mem_span.2 e) (mem_span.2 e')
  rw [transform_sq h.sys (mul_mem hg (det_mem h.mat)), transform_sq h.sys (mul_mem hg (det_mem h'.mat))]
  refine inv_congr (h.sys.pow fun _ => 2) (mul_mem (mul_mem hg (det_mem h'.mat)) (prod_mem fun i _ => sys_hol h.sys i)) ?_
  simpa [hB, hB', _root_.sub_mul] using mem_span.1 (mem_ann.1 this)

theorem res_eq (h : D.IsRes f g α) (c' : Cut D f Q k' A') (e' : g * (k' - 1) ∈ D.ideal f) :
    α = D.mul (g * A'.det) (D.inv Q) := by
  obtain ⟨hf, hg, P, k, A, hP, hA, hk, eq, e, rfl⟩ := h
  have c : Cut D f P k A := ⟨hP, cut_hol hP hk, hA, eq⟩
  obtain ⟨B, B', hB, hB', eB, hS⟩ := hP.exists_le c'.sys
  have hS' := eB ▸ hS
  have := (c.refine hB hS).unique_same (eB ▸ c'.refine hB' hS') hf hg (ideal_trans e hk) e'
  rw [transform hP hB hS (mul_mem hg (det_mem hA)), transform c'.sys hB' hS' (mul_mem hg (det_mem c'.mat)), ← eB]
  rwa [Matrix.det_mul_comm B, Matrix.det_mul_comm B', Matrix.det_mul, Matrix.det_mul, ← mul_assoc, ← mul_assoc] at this

theorem exists_cut (h : D.IsRes f g α) : ∃ P k A, Cut D f P k A ∧ g * (k - 1) ∈ D.ideal f := by
  obtain ⟨-, -, P, k, A, hP, hA, hk, eq, e, -⟩ := h
  exact ⟨P, k, A, ⟨hP, cut_hol hP hk, hA, eq⟩, ideal_trans e hk⟩

theorem res_sys (h : D.IsSys P) (hg : g ∈ D.hol) : D.IsRes P g (D.mul g (D.inv P)) :=
  ⟨sys_hol h, hg, P, 1, 1, h, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, by simp, by simp,
    fun i => ideal_mul hg (ideal_gen i), by simp⟩

theorem res_uniq (h : D.IsRes f g α) (h' : D.IsRes f g β) : α = β := by
  obtain ⟨P, k, A, c, e⟩ := exists_cut h
  rw [res_eq h c e, res_eq h' c e]

theorem res_fin (h : D.IsRes f g α) : D.IsFin α := by
  obtain ⟨-, hg, P, k, A, hP, hA, -, -, -, rfl⟩ := h
  exact fin_mul ⟨P, hP, hP.mul_inv⟩ (mul_mem hg (det_mem hA))

theorem res_congr (h : D.IsRes f g α) (e' : g' - g ∈ D.ideal f) : D.IsRes f g' α := by
  obtain ⟨hf, hg, P, k, A, hP, hA, hk, eq, e, rfl⟩ := h
  have hd := hol_of_ideal hf e'
  refine ⟨hf, by simpa using add_mem hd hg, P, k, A, hP, hA, hk, eq, fun i => ?_, (inv_congr hP (mul_mem hg (det_mem hA)) ?_).symm⟩
  · convert add_mem (e i) (ideal_mul (sys_hol hP i) e') using 1; ring
  · obtain ⟨B, hB, hv⟩ := exists_lift hA
    have := det_mul_mem B (fun i => ⟨f i, hf i⟩) (I := .span (Set.range fun i => ⟨P i, sys_hol hP i⟩)) (z := ⟨_, hd⟩)
      (fun i => mem_span.2 (by rw [hv, ← eq]; exact ideal_mul (cut_hol hP hk) (ideal_gen i))) (mem_span.2 e')
    rw [← _root_.sub_mul, _root_.mul_comm, ← hB]
    simpa only [Subring.coe_mul] using mem_span.1 this

theorem res_add (h : D.IsRes f g α) (h' : D.IsRes f g' β) (hγ : ∃ γ, D.IsRes f (g + g') γ) : D.IsRes f (g + g') (α + β) := by
  obtain ⟨γ, hγ⟩ := hγ
  obtain ⟨P, k, A, c, e⟩ := exists_cut h
  obtain ⟨P', k', A', c', e'⟩ := exists_cut h'
  obtain ⟨B, B', hB, hB', eB, hS⟩ := c.sys.exists_le c'.sys
  have d := c.refine hB hS
  have d' := c'.refine hB' (eB ▸ hS)
  have hk := sub_mem (one_mem _) c.hol
  have C : Cut D f (B.mulVec P) (k + (1 - k) * k') (B * A + (1 - k) • (B' * A')) :=
    ⟨hS, add_mem c.hol (mul_mem hk c'.hol), fun i j => add_mem (d.mat i j) (mul_mem hk (d'.mat i j)), fun i => by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, ← d.eq, ← d'.eq, eB, smul_eq_mul]; ring⟩
  have h1 : g * (k + (1 - k) * k' - 1) ∈ D.ideal f := by convert ideal_mul (sub_mem (one_mem _) c'.hol) e using 1; ring
  have h2 : g' * (k + (1 - k) * k' - 1) ∈ D.ideal f := by convert ideal_mul hk e' using 1; ring
  rwa [res_eq h C h1, res_eq h' C h2, ← (dec_inv hS).add_mul (mul_mem h.2.1 (det_mem C.mat)) (mul_mem h'.2.1 (det_mem C.mat)),
    ← _root_.add_mul, ← res_eq hγ C (by rw [_root_.add_mul]; exact add_mem h1 h2)]

theorem res_mul (h : D.IsRes f g α) (hg' : g' ∈ D.hol) : D.IsRes f (g' * g) (D.mul g' α) := by
  obtain ⟨hf, hg, P, k, A, hP, hA, hk, eq, e, rfl⟩ := h
  exact ⟨hf, mul_mem hg' hg, P, k, A, hP, hA, hk, eq, fun i => by rw [mul_assoc]; exact ideal_mul hg' (e i),
    by rw [mul_assoc, (dec_inv hP).mul_mul hg' (mul_mem hg (det_mem hA))]⟩

theorem res_det (hA : ∀ i j, A i j ∈ D.hol) (h : D.IsRes f g α) (h' : D.IsRes (A.mulVec f) (A.det * g) β)
    (hγ : ∃ γ, D.IsRes (A.mulVec f) g γ) : α = β := by
  obtain ⟨P, k, B, c, e⟩ := exists_cut hγ.choose_spec
  have c' : Cut D f P k (B * A) := ⟨c.sys, c.hol, mat_mul c.mat hA, fun i => by rw [c.eq, Matrix.mulVec_mulVec]⟩
  rw [res_eq h c' (ideal_le (mulVec_mem hA) e), res_eq h' c (by rw [mul_assoc]; exact ideal_mul (det_mem hA) e), Matrix.det_mul]
  congr 1; ring

theorem det_comp (A : Matrix ι ι (X → ℂ_[p])) (φ : Y → X) : (A.map (· ∘ φ)).det = A.det ∘ φ :=
  ((Pi.ringHom fun y => Pi.evalRingHom (fun _ : X => ℂ_[p]) (φ y)).map_det A).symm

omit [DecidableEq ι] in
theorem mulVec_comp (A : Matrix ι ι (X → ℂ_[p])) (φ : Y → X) (i : ι) : (A.map (· ∘ φ)).mulVec (f · ∘ φ) i = A.mulVec f i ∘ φ :=
  ((Pi.ringHom fun y => Pi.evalRingHom (fun _ : X => ℂ_[p]) (φ y)).map_mulVec A f i).symm

theorem res_pull {E : Disc p ι Y} {φ : Y → X} (h : D.IsRes f g α) (hφ : E.IsAdic D φ) :
    E.IsRes (f · ∘ φ) (g ∘ φ) (E.pull D φ α) := by
  obtain ⟨hf, hg, P, k, A, hP, hA, hk, eq, e, rfl⟩ := h
  refine ⟨fun i => hφ.1.comp_mem (hf i), hφ.1.comp_mem hg, _, k ∘ φ, A.map (· ∘ φ), hφ.isSys hP, fun i j => hφ.1.comp_mem (hA i j),
    ideal_comp hφ.1 hk, fun i => by rw [mulVec_comp, ← eq]; rfl, fun i => ideal_comp hφ.1 (e i), ?_⟩
  rw [pull_mul ⟨P, hP, hP.mul_inv⟩ hφ (mul_mem hg (det_mem hA)), hφ.pull_inv hP, det_comp]; rfl

theorem cut_pow (hP : D.IsSys P) (hk : k - 1 ∈ D.ideal P) (hg : g ∈ D.hol) (n : ℕ) :
    D.mul (g * k ^ n) (D.inv P) = D.mul g (D.inv P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_mem hg (pow_mem (cut_hol hP hk) n)
    refine (inv_congr hP this ?_).trans ih
    convert ideal_mul this hk using 1; ring

theorem res_prod {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {g' : Y → ℂ_[p]} {β : M p κ} (h : D.IsRes f g α)
    (h' : E.IsRes f' g' β) :
    (D.prod E).IsRes (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (fun x => g x.1 * g' x.2) (α.tmul β) := by
  obtain ⟨hf, hg, P, k, A, hP, hA, hk, eq, e, rfl⟩ := h
  obtain ⟨hf', hg', P', k', A', hP', hA', hk', eq', e', rfl⟩ := h'
  have l {u} (h : u ∈ D.hol) : u ∘ Prod.fst ∈ (D.prod E).hol := isMor_fst.comp_mem h
  have r {u} (h : u ∈ E.hol) : u ∘ Prod.snd ∈ (D.prod E).hol := isMor_snd.comp_mem h
  have L {u} {f : ι → X → ℂ_[p]} (f' : κ → Y → ℂ_[p]) (h : u ∈ D.ideal f) :=
    ideal_inl (f' · ∘ Prod.snd) (ideal_comp (isMor_fst (E := E)) h)
  have R {u} (f : ι → X → ℂ_[p]) {f' : κ → Y → ℂ_[p]} (h : u ∈ E.ideal f') :=
    ideal_inr (f · ∘ Prod.fst) (ideal_comp (isMor_snd (D := D)) h)
  have G := mul_mem (l hg) (r hg')
  have k1 := cut_hol hP hk
  have k2 := cut_hol hP' hk'
  refine ⟨Sum.rec (fun i => l (hf i)) fun i => r (hf' i), G, _, k ∘ Prod.fst * k' ∘ Prod.snd,
    .fromBlocks ((k' ∘ Prod.snd : X × Y → _) • A.map (· ∘ Prod.fst)) 0 0 ((k ∘ Prod.fst : X × Y → _) • A'.map (· ∘ Prod.snd)),
    hP.prod hP', ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    all_goals simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Matrix.map_apply]
    exacts [mul_mem (r k2) (l (hA i j)), zero_mem _, zero_mem _, mul_mem (l k1) (r (hA' i j))]
  · convert add_mem (L P' hk) (ideal_mul (l k1) (R P hk')) using 1
    ext; simp; ring
  · rintro (i | i) <;> simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Pi.smul_apply, mulVec_comp, ← eq, ← eq'] <;> ext <;> simp <;> ring
  · rintro (i | i)
    · convert ideal_mul (r hg') (L f' (e i)) using 1; ext; simp; ring
    · convert ideal_mul (l hg) (R f (e' i)) using 1; ext; simp; ring
  · have g1 := mul_mem hg (det_mem hA)
    have g2 := mul_mem hg' (det_mem hA')
    rw [hP.inv_prod hP', ← cut_pow hP hk g1 (Fintype.card κ), ← cut_pow hP' hk' g2 (Fintype.card ι),
      ← (dec_inv hP).mul_tmul (dec_inv hP') (mul_mem g1 (pow_mem k1 _)) (mul_mem g2 (pow_mem k2 _)),
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, det_comp, det_comp]
    refine congrArg (fun u => (D.prod E).mul u _) ?_
    ext; simp; ring

end ArtinSoluble.C.Rec.Div
