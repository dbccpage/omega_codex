import Mathlib
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.Tr.CellularHomologyTheory
open CategoryTheory Limits Simplicial SSet Function Finsupp

variable {X Y : SSet.{0}} {n k : ℕ} {A : Y.Subcomplex} {M M' : Type} [AddCommGroup M] [AddCommGroup M']

theorem sk_le (h : ∀ k < n, ∀ x : Y _⦋k⦌, x ∈ A.obj _) : Y.skeleton n ≤ A :=
  iSup₂_le fun k x => (Subcomplex.ofSimplex_le_iff _ _).2 (h k k.2 x.1)
theorem sk_map (f : X ⟶ Y) (h : Y.skeleton n ≤ A) : X.skeleton n ≤ A.preimage f := sk_le fun _ l _ => h _ (Y.mem_skeleton _ l)
theorem epi_of {α : ⦋k⦌ ⟶ ⦋n⦌} {x} (h : Y.map α.op x ∉ (Y.skeleton n).obj _) : Epi α := by
  rw [SimplexCategory.epi_iff_surjective]
  rcases n with _ | n
  · exact fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  by_contra e
  obtain ⟨j, β, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective α e
  rw [op_comp, Functor.map_comp] at h
  exact h ((Y.skeleton _).map β.op (Y.mem_skeleton (Y.δ j x)))
theorem mem_sk {x : Y _⦋n⦌} : x ∈ (Y.skeleton n).obj _ ↔ x ∈ Y.degenerate n :=
  ⟨fun m => by_contra fun e => lt_irrefl n ((Y.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, e⟩ n).1 m),
    fun ⟨_, l, α, y, e⟩ => e ▸ (Y.skeleton _).map α.op (Y.mem_skeleton y l)⟩
theorem δσ_mem (x : Y _⦋n⦌) {j k} (h : k ≠ Fin.castSucc j ∧ k ≠ j.succ) : Y.δ k (Y.σ j x) ∈ (Y.skeleton n).obj _ := by
  simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  rcases n with _ | n
  · omega
  change (Y.σ j ≫ Y.δ k) x ∈ _
  rcases lt_or_ge j.succ k with l | l
  · rw [Y.δ_comp_σ_of_gt' l]; exact mem_sk.2 (Y.σ_mem_degenerate _ _)
  · replace l : k.1 ≤ j.1 + 1 := l
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp only [Fin.val_zero] at *; omega)
    rw [Fin.val_succ] at h l
    obtain ⟨k, rfl⟩ : ∃ a : Fin (n + 2), a.castSucc = k := ⟨⟨k, by omega⟩, rfl⟩
    rw [Y.δ_comp_σ_of_le (show k.1 ≤ j.1 by rw [Fin.val_castSucc] at h l; omega)]; exact mem_sk.2 (Y.σ_mem_degenerate _ _)

def bd : (Y _⦋n + 1⦌ →₀ M) →+ (Y _⦋n⦌ →₀ M) := ∑ j : Fin (n + 2), (-1) ^ j.1 • mapDomain.addMonoidHom (Y.δ j)
theorem bd_single (x : Y _⦋n + 1⦌) (a : M) : bd (single x a) = ∑ j : Fin (n + 2), (-1) ^ j.1 • single (Y.δ j x) a := by simp [bd]
theorem bd_bd (c : Y _⦋n + 2⦌ →₀ M) : bd (bd c) = 0 := by
  let F : Type ⥤ AddCommGrpCat := ⟨fun α => .of (α →₀ M), fun f => AddCommGrpCat.ofHom (mapDomain.addMonoidHom f),
    fun _ => AddCommGrpCat.ext fun _ => mapDomain_id, fun f g => AddCommGrpCat.ext fun _ => mapDomain_comp (f := f) (g := g)⟩
  have e (n) : AddCommGrpCat.homAddEquiv (AlgebraicTopology.AlternatingFaceMapComplex.objD (Y ⋙ F) n) = bd :=
    (map_sum ..).trans (Finset.sum_congr rfl fun _ _ => rfl)
  rw [← e, ← e]
  exact ConcreteCategory.congr_hom (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (Y ⋙ F) n) c
theorem bd_map (f : M →+ M') (c : Y _⦋n + 1⦌ →₀ M) (x) : bd (mapRange f f.map_zero c) x = f (bd c x) := by
  simp [bd, mapDomain_mapRange _ _ f _ f.map_add]

abbrev fil (A : Y.Subcomplex) (n : ℕ) : Y.Subcomplex := A ⊔ Y.skeleton n
def Val (A : Y.Subcomplex) (N : AddSubgroup M) (c : Y _⦋n⦌ →₀ M) : Prop := ∀ x ∉ (fil A n).obj _, c x ∈ N
def IsCyc (A : Y.Subcomplex) : ∀ {n}, (Y _⦋n⦌ →₀ M) → Prop := fun {n} =>
  n.casesOn (fun _ => True) fun n c => ∀ x ∉ (fil A n).obj _, bd c x = 0
def IsBd (A : Y.Subcomplex) (c : Y _⦋n⦌ →₀ M) : Prop := ∃ b, ∀ x ∉ (fil A n).obj _, (c - bd b : Y _⦋n⦌ →₀ M) x = 0
def Acyc (A : Y.Subcomplex) (M : Type) [AddCommGroup M] (n : ℕ) : Prop := ∀ c : Y _⦋n⦌ →₀ M, IsCyc A c → IsBd A c

theorem val_bd {N : AddSubgroup M} {c : Y _⦋n + 1⦌ →₀ M} (h : Val A N c) : Val A N (bd c) := fun y hy => by
  classical
  rw [← c.sum_single, Finsupp.sum, map_sum, Finset.sum_apply']
  refine sum_mem fun x _ => ?_
  simp only [bd_single, Finset.sum_apply', Finsupp.smul_apply]
  have z {j} (m : Y.δ j x ∈ (fil A n).obj _) : (-1) ^ j.1 • single (Y.δ j x) (c x) y = 0 := by rw [single_apply, if_neg (by rintro rfl; exact hy m), smul_zero]
  by_cases m : x ∈ (fil A (n + 1)).obj _
  · rcases m with m | m
    · exact sum_mem fun j _ => by rw [z (.inl (A.map _ m))]; exact N.zero_mem
    · obtain ⟨j, x, rfl⟩ := Set.mem_iUnion.1 (Y.degenerate_eq_iUnion_range_σ.le (mem_sk.1 m))
      rw [Fintype.sum_eq_add j.castSucc j.succ Fin.castSucc_lt_succ.ne fun k hk => z (.inr (δσ_mem x hk))]
      simp [pow_succ]
  · refine sum_mem fun j _ => zsmul_mem ?_ _
    rw [single_apply]; split_ifs
    exacts [h x m, N.zero_mem]

variable {p : ℕ} [Fact p.Prime]
open AddSubgroup in
theorem Acyc.torsion (h : Acyc A (ZMod p) n) (t : ∀ m : M, ∃ a : ℕ, p ^ a • m = 0) : Acyc A M n := by
  classical
  let Good (N : AddSubgroup M) := ∀ c : Y _⦋n⦌ →₀ M, Val A N c → IsCyc A c → IsBd A c
  have step (N m) (g : Good N) (hp : p • m ∈ N) : Good (N ⊔ zmultiples m) := by
    by_cases hm : m ∈ N
    · rwa [sup_eq_left.2 (zmultiples_le.2 hm)]
    let μ := zmultiplesHom M m
    let ρ := Int.castAddHom (ZMod p)
    have k (z : ℤ) : ρ z = 0 ↔ μ z ∈ N := by
      rw [← QuotientAddGroup.eq_zero_iff] at hm hp ⊢
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd z p).trans ?_
      rw [← addOrderOf_eq_prime (x := (m : M ⧸ N)) hp hm]; exact addOrderOf_dvd_iff_zsmul_eq_zero
    intro c v cy
    obtain ⟨z, hz⟩ : ∃ z, Val A N (c - mapRange μ μ.map_zero z) := by
      have (x) (hx : x ∈ N ⊔ zmultiples m) : ∃ z, (x = 0 → z = 0) ∧ x - μ z ∈ N := by
        by_cases e : x = 0
        · exact ⟨0, by simp [e]⟩
        obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := mem_sup.1 hx
        exact ⟨z, fun k => (e k).elim, by simpa [μ]⟩
      choose! z z0 hz using this
      exact ⟨mapRange z (z0 0 (zero_mem _) rfl) c, fun x hx => hz _ (v x hx)⟩
    obtain ⟨b, hb⟩ := h (mapRange ρ ρ.map_zero z) (by
      cases n
      · trivial
      intro x hx
      have := val_bd hz x hx
      rwa [map_sub, Finsupp.sub_apply, cy x hx, zero_sub, neg_mem_iff, bd_map, ← k, ← bd_map] at this)
    obtain ⟨b, rfl⟩ := mapRange_surjective ρ ρ.map_zero ZMod.intCast_surjective b
    obtain ⟨b', e⟩ := g (c - bd (mapRange μ μ.map_zero b)) (fun x hx => by
      have := hb x hx
      rw [Finsupp.sub_apply, bd_map, mapRange_apply, ← map_sub, k] at this
      simpa [bd_map] using add_mem (hz x hx) this) (by
      cases n
      · trivial
      intro x hx; rw [map_sub, bd_bd, sub_zero, cy x hx])
    exact ⟨mapRange μ μ.map_zero b + b', by rwa [map_add, ← sub_sub]⟩
  have pw (a : ℕ) (N m) (g : Good N) (hp : p ^ a • m = 0) : ∃ N', Good N' ∧ N ≤ N' ∧ m ∈ N' := by
    induction a generalizing m with
    | zero => exact ⟨N, g, le_rfl, by rw [pow_zero, one_smul] at hp; simp [hp]⟩
    | succ a ih =>
      obtain ⟨N', g', l, e⟩ := ih (p • m) (by rwa [smul_smul])
      exact ⟨_, step N' m g' e, le_sup_of_le_left l, mem_sup_right (mem_zmultiples m)⟩
  have fin (s : Finset M) : ∃ N, Good N ∧ ∀ m ∈ s, m ∈ N := by
    induction s using Finset.induction with
    | empty => exact ⟨⊥, fun c v _ => ⟨0, by rwa [map_zero, sub_zero]⟩, by simp⟩
    | insert m s _ ih =>
      obtain ⟨N, g, e⟩ := ih
      obtain ⟨N', g', l, e'⟩ := pw _ N m g (t m).choose_spec
      exact ⟨N', g', (Finset.forall_mem_insert ..).2 ⟨e', fun x hx => l (e x hx)⟩⟩
  intro c
  obtain ⟨N, g, e⟩ := fin c.finite_range.toFinset
  exact g c fun x _ => e _ (by simp)

section
variable {K : Type} [CommRing K] {V : Type} [AddCommGroup V] [Module K V]
def el {C : ModuleCat.{0} K} (x : C) : ModuleCat.of K K ⟶ C := ModuleCat.ofHom (LinearMap.toSpanSingleton K C x)
theorem of_epi {C D : ChainComplex (ModuleCat.{0} K) ℕ} (φ : C ⟶ D) (h : QuasiIsoAt φ n) (hk : (ComplexShape.down ℕ).next n = k) (y : D.X n) (e : D.d n k y = 0) :
    ∃ x z, y = φ.f n x + D.d (n + 1) n z := by
  obtain ⟨_, π, s, x, -, z, e⟩ := (HomologicalComplex.epi_homologyMap_iff_up_to_refinements φ (n + 1) n k (by simp) hk).1 inferInstance (el y) (by ext; simpa [el])
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective π).1 s 1
  exact ⟨x a, z a, by simpa [ha, el] using ConcreteCategory.congr_hom e a⟩
theorem of_mono {C D : ChainComplex (ModuleCat.{0} K) ℕ} (φ : C ⟶ D) (h : QuasiIsoAt φ n) (inj : ∀ k, Injective (φ.f k)) (x y) (e : φ.f n x = D.d (n + 1) n y) :
    ∃ z, x = C.d (n + 1) n z := by
  have z (k) : C.d n k x = 0 := inj k (by rw [← ModuleCat.comp_apply, ← φ.comm, ModuleCat.comp_apply, e, ← ModuleCat.comp_apply, D.d_comp_d]; simp)
  obtain ⟨_, π, s, z, e⟩ := (HomologicalComplex.mono_homologyMap_iff_up_to_refinements φ (n + 1) n _ (by simp) rfl).1 inferInstance (el x) (by ext; simp [el, z])
    (el y) (by ext; simpa [el])
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective π).1 s 1
  exact ⟨z a, by simpa [ha, el] using ConcreteCategory.congr_hom e a⟩

attribute [local irreducible] normalizedChainComplex ιNormalizedChainComplex
variable (K) in
def gen (x : Y _⦋n⦌) : (Y.normalizedChainComplex (ModuleCat.of K K)).X n := Y.ιNormalizedChainComplex (R := ModuleCat.of K K) x 1
theorem gen_zero {x} (h : x ∈ Y.degenerate n) : gen K x = 0 := by rw [gen, ιNormalizedChainComplex_eq_zero _ _ h]; rfl
theorem gen_map (f : X ⟶ Y) (x : X _⦋n⦌) : (normalizedChainComplexMap f (ModuleCat.of K K)).f n (gen K x) = gen K (f.app _ x) :=
  ConcreteCategory.congr_hom (ι_normalizedChainComplexMap_f f (ModuleCat.of K K) x) 1
variable (K) in
theorem gen_desc (g : Y _⦋n⦌ → V) : ∃ l : (Y.normalizedChainComplex (ModuleCat.of K K)).X n →ₗ[K] V, ∀ x ∈ Y.nonDegenerate n, l (gen K x) = g x :=
  ⟨(Cofan.IsColimit.desc (Y.isColimitCofanNormalizedChainComplex (ModuleCat.of K K) n) fun x => el (C := .of K V) (g x.1)).hom,
    fun x m => (ConcreteCategory.congr_hom (Cofan.IsColimit.fac (Y.isColimitCofanNormalizedChainComplex (ModuleCat.of K K) n)
    (fun x => el (C := .of K V) (g x.1)) ⟨x, m⟩) 1).trans (one_smul K (g x))⟩
theorem gen_ext (l l' : (Y.normalizedChainComplex (ModuleCat.of K K)).X n →ₗ[K] V) (h : ∀ x ∈ Y.nonDegenerate n, l (gen K x) = l' (gen K x)) (y) : l y = l' y :=
  ConcreteCategory.congr_hom (Y.normalizedChainComplex_hom_ext (f := ModuleCat.ofHom l) (g := ModuleCat.ofHom l') fun x m =>
    ModuleCat.hom_ext (LinearMap.ext_ring (h x m))) y

theorem of_both {C D : ChainComplex (ModuleCat.{0} K) ℕ} (φ : C ⟶ D) (q : ∀ j ≤ n + 1, QuasiIsoAt φ j) (inj : ∀ k, Injective (φ.f k)) (y)
    (e : D.d (n + 1) n y ∈ LinearMap.range (φ.f n).hom) : ∃ x z, y = φ.f (n + 1) x + D.d (n + 1 + 1) (n + 1) z := by
  obtain ⟨x, e⟩ := e
  obtain ⟨w, rfl⟩ := of_mono φ (q n n.le_succ) inj x _ e
  obtain ⟨x, z, e⟩ := of_epi φ (q _ le_rfl) (k := n) (by simp) (y - φ.f _ w)
    ((map_sub ..).trans (sub_eq_zero.2 ((ConcreteCategory.congr_hom (φ.comm _ _) w).trans e).symm))
  exact ⟨w + x, z, by rw [map_add, add_assoc]; exact eq_add_of_sub_eq' e⟩

def ν : (Y _⦋n⦌ →₀ K) →ₗ[K] (Y.normalizedChainComplex (ModuleCat.of K K)).X n := lsum K fun x => (Y.ιNormalizedChainComplex (R := ModuleCat.of K K) x).hom
theorem ν_single (x : Y _⦋n⦌) (a : K) : ν (single x a) = Y.ιNormalizedChainComplex (R := ModuleCat.of K K) x a := lsum_single ..
theorem ν_one (x : Y _⦋n⦌) : ν (single x (1 : K)) = gen K x := ν_single ..
theorem ν_surj : Surjective (ν (Y := Y) (n := n) (K := K)) := by
  obtain ⟨l, e⟩ := gen_desc K fun x : Y _⦋n⦌ => single x (1 : K)
  exact fun y => ⟨l y, gen_ext (ν ∘ₗ l) .id (fun x m => by simp [e x m, ν_one]) y⟩
theorem d_ν (c : Y _⦋n + 1⦌ →₀ K) : (Y.normalizedChainComplex (ModuleCat.of K K)).d (n + 1) n (ν c) = ν (bd c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x a =>
    simp only [bd_single, map_sum, map_zsmul, ν_single]
    rw [← ModuleCat.comp_apply, Y.ιNormalizedChainComplex_d]; simp

theorem acyc_range (f : X ⟶ Y) [Mono f] (hf : ∀ j ≤ n, IsIso (SSet.homologyMap f (ModuleCat.of K K) j)) : Acyc (Subcomplex.range f) K n := by
  classical
  have q (j) (l : j ≤ n) : QuasiIsoAt (normalizedChainComplexMap f (ModuleCat.of K K)) j := by
    have := (quasiIsoAt_iff_isIso_homologyMap _ _).2 (hf j l)
    unfold normalizedChainComplexMap; infer_instance
  have gm {n} := gen_map (K := K) (n := n) f
  generalize normalizedChainComplexMap f (ModuleCat.of K K) = φ at q gm
  have nd {n x} (m : x ∈ X.nonDegenerate n) : f.app _ x ∈ Y.nonDegenerate n := (nonDegenerate_iff_of_mono f x).2 m
  have inj (n) : Injective (φ.f n) := by
    obtain ⟨l, e⟩ := gen_desc K (extend (f.app (.op ⦋n⦌)) (gen K) 0)
    exact LeftInverse.injective (g := l) (gen_ext (l ∘ₗ (φ.f n).hom) .id fun x m =>
      (congrArg l (gm x)).trans ((e _ (nd m)).trans ((injective_of_mono (f.app _)).extend_apply ..)))
  intro c cy
  obtain ⟨x, z, e⟩ : ∃ x z, ν c = φ.f n x + (Y.normalizedChainComplex (ModuleCat.of K K)).d (n + 1) n z := by
    rcases n with _ | n
    · exact of_epi φ (q 0 le_rfl) (k := 0) (by simp) _ (by simp)
    refine of_both φ q inj _ ?_
    rw [d_ν, ← (bd c).sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun y m => ?_
    rw [← smul_single_one, map_smul, ν_one]
    refine Submodule.smul_mem _ _ ?_
    rcases not_imp_comm.1 (cy y) (mem_support_iff.1 m) with ⟨x, rfl⟩ | m
    · exact ⟨_, gm x⟩
    · rw [gen_zero (mem_sk.1 m)]; exact zero_mem _
  obtain ⟨b, rfl⟩ := ν_surj z
  refine ⟨b, fun y hy => ?_⟩
  obtain ⟨l, hl⟩ := gen_desc K fun x => single x (1 : K) y
  have z {x} (m : x ∈ (fil (Subcomplex.range f) n).obj _) : single x (1 : K) y = 0 := by rw [single_apply, if_neg (by rintro rfl; exact hy m)]
  have e1 : l ∘ₗ ν = lapply y := by
    ext x
    by_cases m : x ∈ Y.degenerate n
    · simp [ν_one, gen_zero m, z (.inr (mem_sk.2 m))]
    · simpa [ν_one] using hl x m
  refine (LinearMap.congr_fun e1 (c - bd b)).symm.trans ?_
  rw [LinearMap.comp_apply, map_sub, e, d_ν, add_sub_cancel_right]
  exact gen_ext (l ∘ₗ (φ.f n).hom) 0 (fun x m => (congrArg l (gm x)).trans ((hl _ (nd m)).trans (z (.inl ⟨x, rfl⟩)))) x
end

end ArtinAllFields.Tr.CellularHomologyTheory
