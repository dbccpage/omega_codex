import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.PrimePowerGroups
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
open FiniteProjectiveDimension₂

variable {k : Type} [Field k]

section
variable (K : ChainComplex (ModuleCat.{0} k) ℕ) {L : ChainComplex (ModuleCat.{0} k) ℕ} (n : ℕ)

lemma cycle_iff (x) : K.d (n + 1) n x = 0 ↔ ∃ z, K.iCycles (n + 1) z = x :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.mk _ _ (K.iCycles_d (n + 1) n)).exact_of_f_is_kernel (K.cyclesIsKernel _ _ (by simp))) x

lemma class_zero_iff (z) : K.homologyπ n z = 0 ↔ ∃ w, K.d (n + 1) n w = K.iCycles n z := by
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((ShortComplex.mk _ _
    (K.toCycles_comp_homologyπ (n + 1) n)).exact_of_g_is_cokernel (K.homologyIsCokernel _ _ (by simp))) z).trans (exists_congr fun w => ?_)
  rw [← K.toCycles_i]
  exact ((ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance).eq_iff.symm

lemma class_surj : Function.Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).1 inferInstance

lemma exactAt_succ_iff : K.ExactAt (n + 1) ↔ ∀ x, K.d (n + 1) n x = 0 → ∃ w, K.d (n + 1 + 1) (n + 1) w = x :=
  (K.exactAt_iff' (n + 1 + 1) (n + 1) n (by simp) (by simp)).trans (ShortComplex.moduleCat_exact_iff _)

variable {K} (f : K ⟶ L)

lemma map_class (z) : homologyMap f n (K.homologyπ n z) = L.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z
lemma map_cycle (z) : L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) := ConcreteCategory.congr_hom (cyclesMap_i f n) z

lemma mono_homologyMap_iff : Mono (homologyMap f (n + 1)) ↔
    ∀ x y, K.d (n + 1) n x = 0 → L.d (n + 1 + 1) (n + 1) y = f.f _ x → ∃ w, K.d (n + 1 + 1) (n + 1) w = x := by
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero, (class_surj K _).forall]
  simp only [map_class, class_zero_iff, map_cycle, cycle_iff]
  exact ⟨by rintro h _ y ⟨z, rfl⟩ e; exact h z ⟨y, e⟩, fun h z ⟨y, e⟩ => h _ y ⟨z, rfl⟩ e⟩

lemma epi_homologyMap_iff : Epi (homologyMap f (n + 1)) ↔
    ∀ y, L.d (n + 1) n y = 0 → ∃ x w, K.d (n + 1) n x = 0 ∧ f.f _ x = y + L.d (n + 1 + 1) (n + 1) w := by
  have e (a b) : L.homologyπ (n + 1) a = L.homologyπ _ b ↔ ∃ w, L.iCycles _ a = L.iCycles _ b + L.d (n + 1 + 1) (n + 1) w := by
    rw [← sub_eq_zero, ← map_sub, class_zero_iff]
    exact exists_congr fun w => by rw [map_sub, eq_comm, sub_eq_iff_eq_add']
  rw [ModuleCat.epi_iff_surjective, Function.Surjective, (class_surj L _).forall]
  simp only [(class_surj K (n + 1)).exists, map_class, e, map_cycle, cycle_iff]
  simp
  exact forall_congr' fun _ => exists_comm
end

variable (p : ℕ) {Γ : Type} [Group Γ] (g : Γ) {K L N : ChainComplex (RepresentationDiagram k Γ) ℕ}

lemma lm_per {Z W : RepresentationDiagram k Γ} (f : Z ⟶ W) (a x) : lm f (per p (rho Z g) a x) = per p (rho W g) a (lm f x) := by
  unfold per; split_ifs <;> simp [← map_pow]

abbrev TermSequence (K : ChainComplex (RepresentationDiagram k Γ) ℕ) := ∀ i, und (K.X i)

variable (K) in
def bd (n : ℕ) : TermSequence K →ₗ[k] TermSequence K := LinearMap.pi fun i =>
  (-1 : ℤ) ^ (n + i) • lm (K.d (i + 1) i) ∘ₗ LinearMap.proj (i + 1) + per p (rho (K.X i) g) (n + i) ∘ₗ LinearMap.proj i

lemma bd_apply (n x i) : bd p g K n x i = (-1 : ℤ) ^ (n + i) • lm (K.d (i + 1) i) (x (i + 1)) + per p (rho (K.X i) g) (n + i) (x i) := rfl

def sqMap (f : K ⟶ L) : TermSequence K →ₗ[k] TermSequence L := LinearMap.pi fun i => lm (f.f i) ∘ₗ LinearMap.proj i
@[simp] lemma sqMap_apply (f : K ⟶ L) (x i) : sqMap f x i = lm (f.f i) (x i) := rfl

lemma bd_sqMap (f : K ⟶ L) (n x) : bd p g L n (sqMap f x) = sqMap f (bd p g K n x) := by
  ext i; simp only [bd_apply, sqMap_apply, map_add, map_zsmul, lm_per, ← lm_comp, f.comm]

variable (K) in
def high (n : ℕ) : Submodule k (TermSequence K) := .pi (Set.Iic n) fun _ => ⊥
lemma mem_high {n x} : x ∈ high K n ↔ ∀ i ≤ n, x i = 0 := Iff.rfl

variable (K) in
def bdQ (n : ℕ) : ModuleCat.of k (TermSequence K ⧸ high K (n + 1)) ⟶ .of k (TermSequence K ⧸ high K n) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (bd p g K n) fun x h => mem_high.2 fun i hi => by
    simp [bd_apply, mem_high.1 h i (by omega), mem_high.1 h (i + 1) (by omega)]

variable {p g} (hg : g ^ p = 1)

include hg in
lemma bd_bd {a b : ℕ} (h : Even b ↔ ¬ Even a) (x) : bd p g K a (bd p g K b x) = 0 := by
  ext i
  have dd (x) : lm (K.d (i + 1) i) (lm (K.d (i + 1 + 1) (i + 1)) x) = 0 := congrArg (lm · x) (K.d_comp_d _ _ _)
  have h1 : Even (b + i) ↔ ¬ Even (a + i) := by grind
  have h2 : per p (rho (K.X i) g) (b + (i + 1)) = per p (rho (K.X i) g) (a + i) := by simp only [per, ← add_assoc, Nat.even_add_one, h1, not_not]
  have h3 : (-1 : ℤ) ^ (b + i) = -(-1) ^ (a + i) := by simp only [neg_one_pow_eq_ite, h1]; split_ifs <;> rfl
  have h4 : per p (rho (K.X i) g) (a + i) * per p (rho (K.X i) g) (b + i) = 0 := by
    simp only [per, h1]
    split_ifs <;> simp only [mul_geom_sum, geom_sum_mul] <;> rw [← map_pow, hg, map_one, sub_self]
  have h4 := LinearMap.congr_fun h4 (x i)
  simp only [Module.End.mul_apply, LinearMap.zero_apply] at h4
  simp only [bd_apply, map_add, map_zsmul, dd, lm_per, h2, h3, h4]
  simp

def HomotopyOrbitComplex : ChainComplex (RepresentationDiagram k Γ) ℕ ⥤ ChainComplex (ModuleCat.{0} k) ℕ where
  obj K :=
    { X n := .of k (TermSequence K ⧸ high K n)
      d i j := if h : j + 1 = i then eqToHom (by rw [h]) ≫ bdQ p g K j else 0
      shape _ _ h := dif_neg h
      d_comp_d' := by
        rintro _ _ n rfl rfl
        simp only [dite_true, eqToHom_refl, Category.id_comp]
        exact ModuleCat.hom_ext (LinearMap.ext (Quot.ind fun x => congrArg (high K n).mkQ (bd_bd hg Nat.even_add_one x))) }
  map {K L} f :=
    { f n := ModuleCat.ofHom <| Submodule.mapQ (high K n) (high L n) (sqMap f) fun x h => mem_high.2 fun i hi => by simp [mem_high.1 h i hi]
      comm' := by
        rintro _ n rfl
        simp only [dite_true, eqToHom_refl, Category.id_comp]
        exact ModuleCat.hom_ext (LinearMap.ext (Quot.ind fun x => congrArg (high L n).mkQ (bd_sqMap p g f n x))) }
  map_id _ := hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext (Quot.ind fun _ => rfl))
  map_comp _ _ := hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext (Quot.ind fun _ => rfl))

instance : (HomotopyOrbitComplex (k := k) hg).PreservesZeroMorphisms := ⟨fun _ _ => hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext (Quot.ind fun _ => rfl))⟩

variable (K) in
def homotopyOrbitMk (n : ℕ) : TermSequence K →ₗ[k] ((HomotopyOrbitComplex hg).obj K).X n := (high K n).mkQ

lemma homotopyOrbitComplex_forall_iff {n} {P : ((HomotopyOrbitComplex hg).obj K).X n → Prop} : (∀ x, P x) ↔ ∀ x, P (homotopyOrbitMk K hg n x) := (high K n).mkQ_surjective.forall
lemma homotopyOrbitComplex_exists_iff {n} {P : ((HomotopyOrbitComplex hg).obj K).X n → Prop} : (∃ x, P x) ↔ ∃ x, P (homotopyOrbitMk K hg n x) := (high K n).mkQ_surjective.exists
lemma homotopyOrbitComplex_mk_eq_zero_iff {n x} : homotopyOrbitMk K hg n x = 0 ↔ ∀ i ≤ n, x i = 0 := Submodule.Quotient.mk_eq_zero (high K n)
lemma homotopyOrbitComplex_mk_eq_iff {n x y} : homotopyOrbitMk K hg n x = homotopyOrbitMk K hg n y ↔ ∀ i ≤ n, x i = y i := by rw [← sub_eq_zero, ← map_sub, homotopyOrbitComplex_mk_eq_zero_iff]; simp [sub_eq_zero]
lemma f_borelMk (f : K ⟶ L) (n x) : ((HomotopyOrbitComplex hg).map f).f n (homotopyOrbitMk K hg n x) = homotopyOrbitMk L hg n (sqMap f x) := rfl
lemma d_borelMk (n x) : ((HomotopyOrbitComplex hg).obj K).d (n + 1) n (homotopyOrbitMk K hg _ x) = homotopyOrbitMk K hg n (bd p g K n x) :=
  ConcreteCategory.congr_hom (show ((HomotopyOrbitComplex hg).obj K).d (n + 1) n = bdQ p g K n from dif_pos rfl) _

lemma borel_exactAt_iff (n : ℕ) : ((HomotopyOrbitComplex hg).obj K).ExactAt (n + 1) ↔
    ∀ x, (∀ i ≤ n, bd p g K n x i = 0) → ∃ w, ∀ i ≤ n + 1, bd p g K (n + 1) w i = x i := by
  simp only [exactAt_succ_iff, homotopyOrbitComplex_forall_iff, homotopyOrbitComplex_exists_iff, d_borelMk, homotopyOrbitComplex_mk_eq_zero_iff, homotopyOrbitComplex_mk_eq_iff]

include hg in
lemma staircase (hK : K.Acyclic) {a b : ℕ} (h : Even b ↔ ¬ Even a) (x m) (hx : ∀ i, i + 1 < m → bd p g K a x i = 0) :
    ∃ w, ∀ i < m, bd p g K b w i = x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih fun i hi => hx i (by omega)
    have z (j) : lm (K.d m j) ((x - bd p g K b w) m) = 0 := by
      by_cases e : j + 1 = m
      · subst e
        have : bd p g K a (x - bd p g K b w) j = 0 := by rw [map_sub, bd_bd hg h, sub_zero, hx j (by omega)]
        rwa [bd_apply, Pi.sub_apply _ _ j, hw j (by omega), sub_self, map_zero, add_zero, (isUnit_neg_one.pow _).smul_eq_zero] at this
      · rw [K.shape _ _ e]; rfl
    obtain ⟨u, hu⟩ : ∃ u, lm (K.d (m + 1) m) u = (x - bd p g K b w) m :=
      (ShortComplex.moduleCat_exact_iff _).1 (((K.exactAt_iff' (m + 1) m _ (by simp) rfl).1 (hK m)).map ((evaluation _ _).obj (.star Γ))) _ (z _)
    refine ⟨w + (-1 : ℤ) ^ (b + m) • Pi.single (m + 1) u, fun i hi => ?_⟩
    rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, bd_apply p g b (Pi.single _ _), Pi.single_eq_of_ne hi.ne]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simp [hw i hi, hi.ne]
    · simp [hu, smul_smul, ← mul_pow]

lemma good_borel : Good (HomotopyOrbitComplex (k := k) hg) where
  exact {S} h := by
    have e (i) := h.map_of_exact (eval _ _ i)
    refine shortExact_of_degreewise_shortExact _ fun n => .mk' ((ShortComplex.moduleCat_exact_iff _).2 ?_)
      ((ModuleCat.mono_iff_injective (((HomotopyOrbitComplex hg).map S.f).f n)).2 ?_) ((ModuleCat.epi_iff_surjective (((HomotopyOrbitComplex hg).map S.g).f n)).2 ?_)
    · change ∀ x, ((HomotopyOrbitComplex hg).map S.g).f n x = 0 → ∃ y, ((HomotopyOrbitComplex hg).map S.f).f n y = x
      simp only [homotopyOrbitComplex_forall_iff, homotopyOrbitComplex_exists_iff, f_borelMk, homotopyOrbitComplex_mk_eq_zero_iff, homotopyOrbitComplex_mk_eq_iff]
      intro x hx
      choose! y hy using fun i hi => (lm_exact (e i) (x i)).1 (hx i hi)
      exact ⟨y, hy⟩
    · simp only [Function.Injective, homotopyOrbitComplex_forall_iff, f_borelMk, homotopyOrbitComplex_mk_eq_iff]
      exact fun x y h i hi => have : Mono (S.f.f i) := (e i).mono_f; lm_injective (S.f.f i) (h i hi)
    · simp only [Function.Surjective, homotopyOrbitComplex_forall_iff, homotopyOrbitComplex_exists_iff, f_borelMk, homotopyOrbitComplex_mk_eq_iff]
      intro x
      have this (i) : Epi (S.g.f i) := (e i).epi_g
      choose y hy using fun i => lm_surjective (S.g.f i) (x i)
      exact ⟨y, fun i _ => hy i⟩
  acyclic {K} h := by
    rintro (_ | n)
    · suffices ∀ x, ∃ w, ((HomotopyOrbitComplex hg).obj K).d (0 + 1) 0 w = x from
        (exactAt_iff' _ 1 0 0 (by simp) (by simp)).2 ((ShortComplex.moduleCat_exact_iff _).2 fun x _ => this x)
      refine (homotopyOrbitComplex_forall_iff hg).2 fun x => ?_
      obtain ⟨w, hw⟩ := staircase hg h (a := 1) (b := 0) (by simp) x 1 (by simp)
      exact ⟨_, (d_borelMk hg 0 w).trans ((homotopyOrbitComplex_mk_eq_iff hg).2 fun i hi => hw i (by omega))⟩
    · exact (borel_exactAt_iff hg n).2 fun x hx =>
        (staircase hg h Nat.even_add_one x (n + 2) fun i hi => hx i (by omega)).imp fun w hw i hi => hw i (by omega)

variable (p g) in
def PerEx (Z : RepresentationDiagram k Γ) (a : ℕ) : Prop := ∀ x, per p (rho Z g) a x = 0 → ∃ y, per p (rho Z g) (a + 1) y = x

lemma borel_sing_exactAt_iff {j n : ℕ} (h : j ≤ n) (Z : RepresentationDiagram k Γ) : ((HomotopyOrbitComplex hg).obj (sing j Z)).ExactAt (n + 1) ↔ PerEx p g ((sing j Z).X j) (n + j) := by
  have z {m} (hm : j ≤ m) (x y : TermSequence (sing j Z)) : (∀ i ≤ m, x i = y i) ↔ x j = y j :=
    ⟨fun e => e j hm, fun e i _ => if h : i = j then by subst h; exact e else
      (ModuleCat.subsingleton_of_isZero ((isZero_single_obj_X (.down ℕ) j Z i h).obj _)).elim _ _⟩
  have b (m x) : bd p g (sing j Z) m x j = per p (rho _ g) (m + j) (x j) := add_eq_right.2 (zsmul_zero _)
  have s := Function.surjective_eval (β := fun i => und ((sing j Z).X i)) j
  rw [borel_exactAt_iff, PerEx, s.forall]
  refine forall_congr' fun x => imp_congr ((z h _ 0).trans (by rw [b]; rfl)) ?_
  rw [s.exists]
  exact exists_congr fun w => by rw [z (by omega), b, add_right_comm]

variable [Fact p.Prime] [CharP k p] [Fintype Γ] (ord : orderOf g = p) (gen : ∀ x, x ∈ Subgroup.zpowers g)
include ord gen

lemma perEx_even (Z : RepresentationDiagram k Γ) {a : ℕ} (h : Even a) : PerEx p g Z a ↔ Projective Z := by
  simp [projective_iff_norm ord gen, PerEx, per, Nat.even_add_one, h, sub_eq_zero]

lemma perEx_of_projective (Z : RepresentationDiagram k Γ) (a : ℕ) (h : Projective Z) : PerEx p g Z a := by
  by_cases e : Even a
  · exact (perEx_even ord gen Z e).2 h
  obtain ⟨θ, hθ⟩ := projective_iff_higman.1 h
  simp only [PerEx, per, Nat.even_add_one, e, if_false, not_false_eq_true, if_true]
  intro x hx
  have : ∑ γ, rho Z γ⁻¹ x = 0 := (Equiv.sum_comp (Equiv.inv Γ) (rho Z · x)).trans (by simpa [sum_cyclic gen, ord] using hx)
  rw [← LinearMap.mem_range, show x = ∑ γ, (rho Z γ - 1) (θ (rho Z γ⁻¹ x)) by simp [hθ, ← map_sum, this]]
  refine sum_mem fun γ _ => ?_
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (gen γ)
  rw [map_pow, ← mul_geom_sum]
  exact ⟨_, rfl⟩

lemma Red.homotopyOrbitComplex_exactAt_iff_projective {b d : ℕ} {Z : RepresentationDiagram k Γ} (h : Red b (d + 1) Z K) : ((HomotopyOrbitComplex hg).obj K).ExactAt (d + 1 + 1) ↔ Projective Z := by
  induction h with
  | base => rw [borel_sing_exactAt_iff hg le_rfl, perEx_even ord gen _ ⟨_, rfl⟩]; exact Projective.iso_iff (singleObjXSelf _ _ _)
  | left f hf _ ih => have := (good_borel hg).quasiIso hf; exact (exactAt_iff_of_quasiIsoAt ((HomotopyOrbitComplex hg).map f) _).trans ih
  | right f hf _ ih => have := (good_borel hg).quasiIso hf; exact (exactAt_iff_of_quasiIsoAt ((HomotopyOrbitComplex hg).map f) _).symm.trans ih
  | step j P e f _ hj hP hN _ ih =>
    have z (n) (hn : j ≤ n) := ((borel_sing_exactAt_iff hg hn P).2 (perEx_of_projective ord gen _ _
      (Projective.of_iso (singleObjXSelf _ _ _).symm hP))).of_iso ((HomotopyOrbitComplex hg).mapIso e.symm)
    exact (cone_exactAt_congr ((good_borel hg).isCone hN) _ (z _ (by omega)) (z _ (by omega))).trans ih

theorem derivedConeFiniteProjDim_iff_bd (f : K ⟶ L) {d : ℕ} (h : ∀ n, d < n → QuasiIsoAt f n) : DerivedConeFiniteProjDim (der.map f) ↔
    (∀ x y, (∀ i ≤ d, bd p g K d x i = 0) → (∀ i ≤ d + 1, bd p g L (d + 1) y i = sqMap f x i) → ∃ w, ∀ i ≤ d + 1, bd p g K (d + 1) w i = x i) ∧
    ∀ y, (∀ i ≤ d + 1, bd p g L (d + 1) y i = 0) →
      ∃ x w, (∀ i ≤ d + 1, bd p g K (d + 1) x i = 0) ∧ ∀ i ≤ d + 1 + 1, sqMap f x i = (y + bd p g L (d + 1 + 1) w) i := by
  have hg : g ^ p = 1 := ord ▸ pow_orderOf_eq_one g
  obtain ⟨N, hN⟩ := exists_isCone f
  obtain ⟨Z, hZ⟩ := exists_red (d + 1).zero_le N (by simp) fun n hn => cone_exactAt hN n (h n (by omega)) fun m e => h m (by omega)
  have : (∃ r, HasProjectiveDimensionLT Z (r + 1)) ↔ Projective Z :=
    ⟨fun ⟨_, h⟩ => projective_of_dim h, fun _ => ⟨0, inferInstanceAs (HasProjectiveDimensionLT Z 1)⟩⟩
  rw [cone_derivedConeFiniteProjDim_iff hN, hZ.exists_projDimLE_iff_hasProjectiveDimensionLT, this, ← hZ.homotopyOrbitComplex_exactAt_iff_projective hg ord gen, cone_exactAt_iff ((good_borel hg).isCone hN), and_comm]
  simp only [Nat.add_right_cancel_iff, forall_eq, mono_homologyMap_iff, epi_homologyMap_iff, homotopyOrbitComplex_forall_iff, homotopyOrbitComplex_exists_iff, d_borelMk, f_borelMk, ← map_add,
    homotopyOrbitComplex_mk_eq_zero_iff, homotopyOrbitComplex_mk_eq_iff]

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
