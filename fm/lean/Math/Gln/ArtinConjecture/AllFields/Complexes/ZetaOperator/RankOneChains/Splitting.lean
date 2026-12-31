import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Ch
variable {R M N ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N]

theorem htpy_proj (h : IsDifferentialGraded R M) [Module.Projective R M] {P : Module.End R M} (deg : ∀ n, ∀ x ∈ DifferentialGrading.X n, P x ∈ DifferentialGrading.X n) (dP : ∀ x, d (P x) = 0)
    (Pd : ∀ x, P (d x) = 0) (eq : ∀ n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ y, d y = x - P x) : Htpy R 0 id P := by
  let D : Module.End R M := ⟨d.toAddHom, h.d_smul⟩
  have m (n x) (hx : x ∈ DifferentialGrading.X n) : x - P x ∈ h.piece n ⊓ (LinearMap.range D).comap P :=
    ⟨(DifferentialGrading.X n).sub_mem hx (deg n x hx), (eq n _ (deg n x hx) (dP x)).imp fun _ e => e.trans (map_sub P _ _).symm⟩
  obtain ⟨H, a, b⟩ := h.exists_nullHtpy D (fun n => h.piece n ⊓ (LinearMap.range D).comap P) (by
    rintro n z ⟨hz, y, hy : d y = _⟩ c
    obtain ⟨y', hy'⟩ := eq n z hz c
    obtain ⟨w, mw, e⟩ := h.exists_homog hz ⟨y' + y, by simp [hy, hy']⟩
    exact ⟨_, m _ w mw, show d _ = _ by simp [e, dP]⟩) (1 - P) m fun x => show d _ = _ by simp [dP, Pd]
  exact ⟨H, fun n x hx => (a n x hx).1, b⟩

theorem factor (h : IsDifferentialGraded R M) [Module.Projective R M] {Z : Module.End R M} (hZ : IsHom 0 Z) (m : ι → M →ₗ[R] R) (dg : ι → ℤ)
    (md : ∀ η x, m η (d x) = 0) (m0 : ∀ η n, ∀ x ∈ DifferentialGrading.X n, dg η ≠ n → m η x = 0)
    (co : ∀ n : ℤ, ∃ (J : Type) (_ : Fintype J) (φ : J → M →ₗ[R] R), (∀ j x, φ j (d x) = 0) ∧
      (∀ x ∈ DifferentialGrading.X n, d x = 0 → (∀ j, φ j x = 0) → ∃ y, d y = x) ∧ (∀ w : J → R, ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ ∀ j, φ j x = w j) ∧
      ∀ j, ∃ a η, dg η = n ∧ ∀ x, d x = 0 → φ j (Z x) = m η x * a) :
    ∃ (e : ι → M) (F : Module.End R M), (∀ η, e η ∈ DifferentialGrading.X (dg η) ∧ d (e η) = 0) ∧ Htpy R 0 Z F ∧
      ∀ (W : Finset ι) n, (∀ η, dg η = n → η ∈ W) → ∀ x ∈ DifferentialGrading.X n, F x = ∑ η ∈ W, m η x • e η := by
  choose J _ φ φd inj surj a η hη eq using co
  choose e em ec φe using fun n j => surj n (Pi.single j 1)
  have mk (ψ : ∀ n, J n → M →ₗ[R] R) (ψd : ∀ n j x, ψ n j (d x) = 0) : ∃ P : Module.End R M, IsHom 0 P ∧ (∀ n, ∀ x ∈ DifferentialGrading.X n, P x ∈ DifferentialGrading.X n) ∧
      (∀ x, d (P x) = 0 ∧ P (d x) = 0) ∧ ∀ n, ∀ x ∈ DifferentialGrading.X n, P x = ∑ j, ψ n j x • e n j := by
    obtain ⟨P, hP⟩ := h.exists_glue (N := M) fun n => ∑ j, (ψ n j).smulRight (e n j)
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply] at hP
    have a (n x) (hx : x ∈ DifferentialGrading.X n) : P x ∈ DifferentialGrading.X n := hP n x hx ▸ sum_mem fun j _ => h.smul_mem _ (em n j)
    have b : ∀ x, d (P x) = 0 ∧ P (d x) = 0 := h.induct (fun n x hx => by simp [hP n x hx, hP _ _ (h.d_mem hx), h.d_smul, ec, ψd]) (by simp +contextual)
    exact ⟨P, ⟨fun n x hx => by simpa using a n x hx, by simp [b]⟩, a, b, hP⟩
  obtain ⟨P, hP, Pm, Pd, eP⟩ := mk φ φd
  obtain ⟨F, hF, -, -, eF⟩ := mk (fun n j => (m (η n j)).smulRight (a n j)) (by simp [md])
  have H := htpy_proj h Pm (fun x => (Pd x).1) (fun x => (Pd x).2) fun n x hx c =>
    inj n _ (sub_mem hx (Pm n x hx)) (by simp [c, Pd]) (by simp [eP n x hx, φe, Pi.single_apply])
  refine ⟨fun ξ => ∑ j with η (dg ξ) j = ξ, a _ j • e _ j, F, fun ξ => ⟨sum_mem fun j _ => h.smul_mem _ (em _ j), by simp [h.d_smul, ec]⟩,
    ((H.left hZ).trans ((H.right hZ).right hP)).trans (.trans (.of_eq (h.induct (fun n x hx => ?_) (by simp +contextual))) (H.left hF).symm),
    fun W n hW x hx => ?_⟩
  · simp [eF n _ (Pm n x hx), eP n (Z (P x)) (by simpa using hZ.deg (Pm n x hx)), eq n _ _ (Pd x).1]
  rw [eF n x hx, ← Finset.sum_fiberwise_of_maps_to fun j _ => hW _ (hη n j)]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_congr rfl (g := fun j => m ξ x • a n j • e n j) (by simp +contextual [mul_smul]), ← Finset.smul_sum]
  rcases eq_or_ne (dg ξ) n with rfl | c
  · rfl
  · simp [m0 ξ n x hx c]

structure Coords (L : List ι) (co : List ι → M →ₗ[R] N) : Prop where
  dg : IsDifferentialGraded R M
  deg : ∀ η (n : ℤ), ∀ x ∈ DifferentialGrading.X n, (η.length : ℤ) ≠ n → co η x = 0
  co_d : ∀ η x, co η (d x) = 0
  inj : ∀ x, d x = 0 → (∀ η, η.Sublist L → co η x = 0) → ∃ y, d y = x
  surj : ∀ w : List ι → N, ∃ x, d x = 0 ∧ ∀ η, η.Sublist L → co η x = w η
  swap : ∀ a b η x, d x = 0 → co (a :: b :: η) x + co (b :: a :: η) x = 0

theorem apply_part {N : Type} [AddCommGroup N] (h : IsDifferentialGraded R M) (f : M →+ N) {n : ℤ} (z : ∀ i, ∀ x ∈ DifferentialGrading.X i, n ≠ i → f x = 0) : ∀ x, f (h.part n x) = f x :=
  h.induct (fun i x hx => by rw [h.part_apply n hx]; split_ifs with c; exacts [rfl, by simp [z i x hx (Ne.symm c)]]) (by simp +contextual)

structure Caps (co : List ι → M →ₗ[R] N) (κ : ι → M → M) : Prop where
  hom : ∀ a, IsHom (-1) (κ a)
  zero : ∀ a, κ a 0 = 0
  eq : ∀ a η x, d x = 0 → co (a :: η) x = (-1 : ℤ) ^ η.length • co η (κ a x)

variable {L : List ι} {co : List ι → M →ₗ[R] N} {κ : ι → M → M} {n : ℤ} {x : M}

theorem Caps.isHom (c : Caps co κ) : ∀ ξ : List ι, IsHom (-ξ.length) (ξ.foldr κ ·)
  | [] => .id
  | a :: ξ => ((c.hom a).comp (c.isHom ξ)).cast (by simp [add_comm])

theorem Caps.cycle (c : Caps co κ) (h : d x = 0) (ξ : List ι) : d (ξ.foldr κ x) = 0 := by
  induction ξ <;> simp [*, (c.hom _).comm, c.zero]

theorem Caps.word (c : Caps co κ) (ξ η : List ι) : ∃ e : ℕ, ∀ x, d x = 0 → co (ξ.reverse ++ η) x = (-1 : ℤ) ^ e • co η (ξ.foldr κ x) := by
  induction ξ generalizing η with
  | nil => exact ⟨0, by simp⟩
  | cons a ξ ih =>
    obtain ⟨e, he⟩ := ih (a :: η)
    exact ⟨e + η.length, fun x hx => by simp [he x hx, c.eq a η (ξ.foldr κ x) (c.cycle hx ξ), pow_add, mul_smul]⟩

namespace Coords
variable (h : Coords L co)
include h

theorem inj_deg (m : x ∈ DifferentialGrading.X n) (c : d x = 0) (z : ∀ η : List ι, η.Sublist L → η.length = n → co η x = 0) : ∃ y, d y = x :=
  h.inj x c fun η s => if e : _ then z η s e else h.deg η n x m e

theorem surj_deg (n : ℤ) (w : List ι → N) : ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ ∀ η : List ι, η.Sublist L → η.length = n → co η x = w η := by
  obtain ⟨x, c, e⟩ := h.surj w
  exact ⟨_, h.dg.part_mem n x, by simp [h.dg.d_part, c], fun η s l => (apply_part h.dg (co η).toAddMonoidHom (l ▸ h.deg η) x).trans (e η s)⟩

theorem exact (l : L.length < n) : ExactAt M n := fun _ m c => h.inj_deg m c fun η s e => by have := s.length_le; omega

theorem inj_top (m : x ∈ DifferentialGrading.X L.length) (c : d x = 0) (z : co L x = 0) : ∃ y, d y = x :=
  h.inj_deg m c fun η s e => by rwa [s.eq_of_length (by omega)]

theorem perm (c : Caps co κ) {η η' : List ι} (p : η.Perm η') : ∃ e : ℕ, ∀ x, d x = 0 → co η x = (-1 : ℤ) ^ e • co η' x := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons a p ih => exact ih.imp fun e he x hx => by rw [c.eq _ _ _ hx, c.eq _ _ _ hx, he (κ a x) (c.cycle hx [a]), p.length_eq, smul_comm]
  | swap a b η => exact ⟨1, fun x hx => by simpa [eq_neg_iff_add_eq_zero] using h.swap _ _ η x hx⟩
  | trans _ _ a b => obtain ⟨⟨e, he⟩, f, hf⟩ := And.intro a b; exact ⟨e + f, fun x hx => by rw [he x hx, hf x hx, pow_add, mul_smul]⟩

theorem dual (c : Caps co κ) (two : IsUnit (2 : R)) (nd : L.Nodup) {η : List ι} (s : η.Sublist L) : ∃ (ξ : List ι) (e : ℤ), L.length = η.length + ξ.length ∧
    ∀ x ∈ DifferentialGrading.X L.length, d x = 0 → ∀ η', η'.Sublist L → e • co η' (ξ.foldr κ x) = if η' = η then co L x else 0 := by
  obtain ⟨ξ, p⟩ := s.exists_perm_append
  obtain ⟨e, he⟩ := h.perm c (p.trans (List.perm_append_comm.trans (ξ.reverse_perm.symm.append_right η)))
  obtain ⟨f, hf⟩ := c.word ξ η
  have l := p.length_eq.trans List.length_append
  refine ⟨ξ, (-1) ^ e * (-1) ^ f, l, fun x m hx η' s' => ?_⟩
  split_ifs with ne
  · rw [ne, he x hx, hf x hx, mul_smul]
  obtain ⟨g, hg⟩ := c.word ξ η'
  refine smul_eq_zero_of_right _ ((isUnit_neg_one.pow g).smul_eq_zero.1 ((hg x hx).symm.trans ?_))
  by_cases n : (ξ.reverse ++ η').Nodup
  · refine h.deg _ _ x m fun e => ne ((nd.perm_iff_eq_of_sublist s' s).1 (((nd.sublist s').subperm fun a ha => ?_).perm_of_length_le (by simp at e; omega)))
    exact (List.mem_append.1 (p.subset (s'.subset ha))).resolve_right fun k => List.disjoint_of_nodup_append n (List.mem_reverse.2 k) ha
  obtain ⟨a, ha⟩ := not_forall_not.1 (mt List.nodup_iff_sublist.2 n)
  obtain ⟨θ, p⟩ := ha.exists_perm_append
  obtain ⟨e, he⟩ := h.perm c p
  exact (he x hx).trans (smul_eq_zero_of_right _ (two.smul_eq_zero.1 ((two_smul R _).trans (h.swap a a θ x hx))))

omit h in
theorem split [Module.Projective R M] {C : Type} [Finite C] {co : List ι → M →ₗ[R] C → R} (h : Coords L co) (c : Caps co κ) (two : IsUnit (2 : R))
    (nd : L.Nodup) : ∃ (J : Type) (_ : Fintype J) (ξ : J → List ι) (ω : J → M) (φ : J → M →ₗ[R] R),
    (∀ j, (ξ j).length ≤ L.length ∧ ω j ∈ DifferentialGrading.X L.length ∧ d (ω j) = 0 ∧ (∀ x, φ j (d x) = 0) ∧
      (∀ n : ℤ, ∀ x ∈ DifferentialGrading.X n, L.length - (ξ j).length ≠ n → φ j x = 0) ∧ ∀ x y, (∀ η, co η x = co η y) → φ j x = φ j y) ∧
    Htpy R 0 id fun x => ∑ j, φ j x • (ξ j).foldr κ (ω j) := by
  have := Fintype.ofFinite C
  have : Fintype {η : List ι // η.Sublist L} := .subtype L.sublists.toFinset (by simp)
  choose ξ e l du using fun η : {η : List ι // η.Sublist L} => h.dual c two nd η.2
  choose ω m cy hω using fun a : C => h.surj_deg L.length fun _ => Pi.single a 1
  obtain ⟨φ, hφ⟩ : ∃ φ : {η : List ι // η.Sublist L} × C → M →ₗ[R] R, ∀ j x, φ j x = co j.1 x j.2 * e j.1 :=
    ⟨fun j => (LinearMap.proj (φ := fun _ => R) j.2 ∘ₗ co j.1).smulRight (e j.1 : R), fun _ _ => rfl⟩
  refine ⟨_ × C, inferInstance, fun j => ξ j.1, fun j => ω j.2, φ, fun j => ?_, ?_⟩
  · have := l j.1
    beta_reduce
    exact ⟨by omega, m _, cy _, by simp [hφ, h.co_d], fun n x hx ne => by simp [hφ, h.deg j.1 n x hx (by omega)], fun x y e => by simp [hφ, e]⟩
  obtain ⟨P, hP⟩ : ∃ P : Module.End R M, ∀ x, P x = ∑ j, φ j x • (ξ j.1).foldr κ (ω j.2) := ⟨∑ j, (φ j).smulRight ((ξ j.1).foldr κ (ω j.2)), by simp⟩
  have dP (x) : d (P x) = 0 := by simp [hP, h.dg.d_smul, c.cycle (cy _)]
  refine (htpy_proj h.dg (fun n x hx => ?_) dP (by simp [hP, hφ, h.co_d]) fun _ x _ hx => h.inj _ (by simp [hx, dP]) fun η s => ?_).trans (.of_eq hP)
  · refine hP x ▸ sum_mem fun j _ => ?_
    by_cases ne : (j.1.1.length : ℤ) = n
    · rw [show n = L.length + -(ξ j.1).length by have := l j.1; omega]; exact h.dg.smul_mem _ ((c.isHom _).deg (m _))
    · simp [hφ, h.deg _ n x hx ne]
  simp only [map_sub, hP, map_sum, map_smul, hφ, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, du _ _ (m _) (cy _) η s, hω _ L (.refl _) rfl]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single ⟨η, s⟩ fun b ne => by simp [show η ≠ b.1 from fun e => ne (Subtype.ext e.symm)]]
  ext; simp [Pi.single_apply]
end Coords

variable {q : ℕ} [Module (Cyc R q) M]

variable (R q) in
structure IsElementZigzag (n : ℤ) (x : ℕ → M) : Prop where
  mem : ∀ i : ℕ, x i ∈ DifferentialGrading.X (n - i)
  eq : ∀ i, d (x i) = (n.negOnePow : ℤ) • per R q i • x (i + 1)

variable (h : Coords L co) (up : IsDifferentialGraded (Cyc R q) M) (c : IsCyc R q) (z : ∀ η i (x : M), co η (per R q i • x) = 0)
include h up c z

theorem Coords.zigzag_eq_d_add_per_smul_of_co_eq_zero {x : ℕ → M} (hx : IsElementZigzag R q n x) (e : ∀ (i : ℕ) (η : List ι), η.Sublist L → η.length = n - i → co η (x i) = 0) (i : ℕ) :
    ∃ w w', x i = d w + per R q i • w' := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n - i < k := exists_nat_gt _
  induction k generalizing i with
  | zero => exact ⟨0, 0, by simpa [up.neg _ hk] using hx.mem i⟩
  | succ k ih =>
    obtain ⟨w, w', hw⟩ := ih (i + 1) (by omega)
    obtain ⟨y, hy⟩ := h.inj (x i - (n.negOnePow : ℤ) • per R q i • w)
      (by rw [map_sub, hx.eq, hw, smul_add, smul_smul, c.per_mul, map_zsmul, up.d_smul, zero_smul, add_zero, sub_self])
      fun η s => by rw [map_sub, map_zsmul, z, smul_zero, sub_zero]; exact if l : _ then e i η s l else h.deg _ _ _ (hx.mem i) l
    exact ⟨y, (n.negOnePow : ℤ) • w, by rw [hy, smul_comm, sub_add_cancel]⟩

theorem Coords.exists_isElementZigzag_co_eq (n : ℤ) (w : ℕ → List ι → N) :
    ∃ x, IsElementZigzag R q n x ∧ ∀ (i : ℕ) (η : List ι), η.Sublist L → η.length = n - i → co η (x i) = w i η := by
  have key (k j : ℕ) (hk : n - j < k) : ∃ x : ℕ → M, ∀ i ≥ j, x i ∈ DifferentialGrading.X (n - i) ∧ d (x i) = (n.negOnePow : ℤ) • per R q i • x (i + 1) ∧
      ∀ η : List ι, η.Sublist L → η.length = n - i → co η (x i) = w i η := by
    generalize (n.negOnePow : ℤ) = ε
    induction k generalizing j with
    | zero => exact ⟨0, fun i _ => ⟨zero_mem _, by simp, by omega⟩⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih (j + 1) (by omega)
      obtain ⟨m, e, -⟩ := hx _ le_rfl
      obtain ⟨y, my, hy⟩ := up.exists_homog (zsmul_mem (up.smul_mem (per R q j) m) ε) (h.inj _
        (by rw [map_zsmul, up.d_smul, e, smul_comm _ ε, smul_smul (per R q j), c.per_mul]; simp) fun η _ => by rw [map_zsmul, z, smul_zero])
      obtain ⟨v, mv, cv, hv⟩ := h.surj_deg (n - j) fun η => w j η - co η y
      refine ⟨Function.update x j (v + y), fun i hi => ?_⟩
      rw [Function.update_of_ne (a := i + 1) (by omega)]
      rcases hi.eq_or_lt with rfl | lt
      · rw [Function.update_self]
        exact ⟨add_mem mv (by convert my using 2; omega), by simp [cv, hy], fun η s l => by simp [hv η s l]⟩
      · rw [Function.update_of_ne lt.ne']; exact hx i lt
  obtain ⟨x, hx⟩ := key (n.toNat + 1) 0 (by omega)
  choose a b e using fun i => hx i i.zero_le
  exact ⟨x, ⟨a, b⟩, e⟩

end ArtinAllFields.Zeta.RankOneChains
