import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.ModuleSums

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open scoped Grand.GradedComplexes

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R] (y : Form 𝒜)
  (M : GrMod 𝒜 (Spaces R)) {N : GrMod 𝒜 (Spaces R)}

def lasting : GrMod 𝒜 (Spaces R) := image ((toTwistF 𝒜 _ y.cen y.g).app M)

def toScalarImage : M ⟶ lasting y M := factorThruImage ((toTwistF 𝒜 _ y.cen y.g).app M)

def ofScalarImage (a) : (lasting y M).obj a ⟶ M.obj (a + y.g) := (image.ι ((toTwistF 𝒜 _ y.cen y.g).app M)).app a

instance : Epi (toScalarImage y M) := inferInstanceAs (Epi (factorThruImage _))

instance (a) : Mono (ofScalarImage y M a) := (GrMod.eval _ _ a).map_mono (image.ι _)

@[reassoc] theorem lasting_fac (a) : (toScalarImage y M).app a ≫ ofScalarImage y M a = M.act a (a + y.g) y.x := GrMod.congr_app (image.fac ((toTwistF 𝒜 _ y.cen y.g).app M)) a

theorem rank_lasting {a V} (f : V ⟶ M.obj a) : rank (f ≫ (toScalarImage y M).app a) = rank (f ≫ M.act a (a + y.g) y.x) := by rw [← lasting_fac, ← Category.assoc, rank_comp_mono _ (ofScalarImage ..)]

theorem len_lasting (a) : len ((lasting y M).obj a) = rank (M.act a (a + y.g) y.x) := (rank_eq_len _ _ (lasting_fac y M a)).symm

variable {y M}

theorem exists_lasting {z} (dvd : z ∣ y) (f : M ⟶ N) : ∃ g, toScalarImage z M ≫ g = f ≫ toScalarImage y N := ⟨_, Abelian.comp_epiDesc _ _ <| GrMod.hom_ext fun a => by
  obtain ⟨w, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  refine zero_of_comp_mono (ofScalarImage _ N a) ?_
  simp only [GrMod.comp_app, Category.assoc]
  rw [lasting_fac, ← f.comm, Grand.GradedComplexes.mul_x, ← M.act_comp (b := a + z.g) (by simpa using z.mem), ← lasting_fac]
  simp only [Category.assoc, ← GrMod.comp_app_assoc (kernel.ι _), kernel.condition, GrMod.zero_app, zero_comp]⟩

variable (y R) in
abbrev scalarImageFunctor : GrMod 𝒜 (Spaces R) ⥤ GrMod 𝒜 (Spaces R) :=
  have e {M N : GrMod 𝒜 (Spaces R)} (f : M ⟶ N) := (exists_lasting (dvd_refl y) f).choose_spec
  { obj := lasting y, map f := (exists_lasting (dvd_refl y) f).choose
    map_id M := (cancel_epi (toScalarImage y M)).1 (by rw [e, Category.id_comp, Category.comp_id])
    map_comp f g := (cancel_epi (toScalarImage y _)).1 (by rw [e (f ≫ g), reassoc_of% e f, e g, Category.assoc]) }

theorem lasting_map (f : M ⟶ N) : toScalarImage y M ≫ (scalarImageFunctor R y).map f = f ≫ toScalarImage y N := (exists_lasting dvd_rfl f).choose_spec

instance : (scalarImageFunctor R y).Additive := ⟨fun {_ _ f g} => (cancel_epi (toScalarImage y _)).1 (by
  rw [Preadditive.comp_add, lasting_map (f + g), lasting_map f, lasting_map g, Preadditive.add_comp])⟩

end

variable {r N K : ℕ} {l : Stage r} {M T C : l.Mod} {η δ A ℓ : ℝ} {t : l.Cx → ℝ} {σ : l.Mod → ℝ} {y z : Form l.𝒜}

variable (l N σ y A ℓ) in
def BlindSmallOnKilledModules : Prop := ∀ ⦃M : l.Mod⦄ ⦃η⦄, 0 ≤ η → IsNearlyRegularModule l N M η → (∀ a, M.act a (a + y.g) y.x = 0) → (∀ n ∈ Icc 1 N, ℓ * len (M.obj (n • l.h)) ≤ η) → |σ M| ≤ A * η

theorem BlindSmallOnKilledModules.of_dvd (h : BlindSmallOnKilledModules N l A ℓ σ y) (dvd : z ∣ y) : BlindSmallOnKilledModules N l A ℓ σ z := fun M _ p fair k => h p fair fun a => by
  obtain ⟨w, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  rw [Grand.GradedComplexes.mul_x, ← M.act_comp (b := a + z.g) (by simpa using z.mem), k, zero_comp]

theorem IsNearlyRegularModule.quot (h : IsNearlyRegularModule l N M δ) (p : M ⟶ T) [∀ a, Epi (p.app a)] : (∀ n ∈ Icc 1 N, Robustness.Ranks.koszulHomologyLength₃ l.ample.axes T (n • l.h) ≤ η) → IsNearlyRegularModule l N T η :=
  IsNearlyRegularModule.of_cover (J := Unit) (fun _ => h) (fun _ => p) (by simp [rank_epi_comp])

theorem mul_len_le_of_epi_for_leak (p : M ⟶ T) [Epi p] (h : 0 ≤ ℓ ∧ ∀ n ∈ Icc 1 N, ℓ * len (M.obj (n • l.h)) ≤ η) : 0 ≤ ℓ ∧ ∀ n ∈ Icc 1 N, ℓ * len (T.obj (n • l.h)) ≤ η :=
  ⟨h.1, fun n m => (mul_le_mul_of_nonneg_left ((rank_of_epi (p.app _)).ge.trans (rank_le_src _)) h.1).trans (h.2 n m)⟩

theorem IsTestValue.stable (w : IsTestValue l N 1 t σ) (blind : BlindSmallOnKilledModules N l A ℓ σ y) (A0 : 0 ≤ A) (le : N ≤ K) (fair : IsNearlyRegularModule l N M δ) {v} (has : Has K l σ M v η) (ψ : M ⟶ T)
    (leak : 0 ≤ ℓ ∧ ∀ n ∈ Icc 1 N, ℓ * len (M.obj (n • l.h)) ≤ η)
    (near : ∀ n ∈ Icc 1 (K + r + 1), letI c := n • l.h; len (T.obj c) + rank (M.act (c - y.g) c y.x) ≤ 2 * rank (M.act (c - y.g) c y.x ≫ ψ.app c) + η) :
    Has K l σ T v ((N + (A + 1) * (1 + weight r)) * η) := by
  obtain ⟨φ, eq⟩ : ∃ φ : M.twist (-y.g) ⟶ M, ∀ c, φ.app c = M.act (c + -y.g) c y.x := ⟨GrMod.homMk (fun c => M.act (c + -y.g) c y.x) fun a b x m =>
    (M.act_comp (by rwa [add_sub_add_right_eq_sub]) ..).trans ((congrArg _ (y.central x)).trans (M.act_comp (by simpa using y.mem) ..).symm), fun _ => rfl⟩
  have η0 := (abs_nonneg _).trans has.value; have w0 := weight_pos r
  have zero {a c} (e : c + -y.g = a) : M.act a c y.x ≫ (cokernel.π φ).app c = 0 := by subst e; rw [← eq]; exact GrMod.congr_app (cokernel.condition φ) c
  have error n (m : n ∈ Icc 1 (K + r + 1)) : isoError ((biprod.lift ψ (cokernel.π φ)).app ((n : ℕ) • l.h)) ≤ η := by
    replace near := near n m
    generalize n • l.h = c at near
    rw [sub_eq_add_neg, ← eq] at near
    have law := rank_frobenius (φ.app c) ((biprod.lift ψ (cokernel.π φ)).app c) ((biprod.snd : T ⊞ _ ⟶ _).app c)
    have less := rank_comp_le_left ((φ ≫ biprod.lift ψ (cokernel.π φ)).app c) ((biprod.fst : _ ⟶ T).app c)
    simp only [← GrMod.comp_app, Category.assoc, biprod.lift_fst, biprod.lift_snd, cokernel.condition, GrMod.zero_app, RamanujanBound.rank_zero] at law less near
    rw [isoError_eq_sub, len_sum, ← rank_of_epi ((cokernel.π φ).app c)]; linarith only [law, less, near, rank_cokernel φ c]
  have flaws n (m : n ∈ Icc 1 K) : koszulHomologyLength₃ l.ample.axes T (n • l.h) + koszulHomologyLength₃ l.ample.axes (cokernel φ) (n • l.h) ≤ (1 + weight r) * η := by
    grw [← defect_biprod, (defect_le_add_of_isoError_le (η := η) (biprod.lift ψ (cokernel.π φ)) fun k o => by
      rw [IsAmple.axes_h, ← add_smul]; exact error _ (by rw [mem_Icc] at m ⊢; omega)).2, has.flaw n m, one_add_mul]
  refine ⟨fun n m => (le_of_add_le_of_nonneg_left (flaws n m) koszulHomologyLength_nonneg₂).trans (by linarith only [show 0 ≤ (N + A * (1 + weight r)) * η by positivity]), ?_⟩
  have none := blind (by positivity) (fair.quot (cokernel.π φ) fun n m => le_of_add_le_of_nonneg_right (flaws n (Icc_subset_Icc_right le m)) koszulHomologyLength_nonneg₂)
    (fun a => zero_of_epi_comp ((cokernel.π φ).app a) (((cokernel.π φ).comm ..).symm.trans (zero (add_neg_cancel_right ..)))) fun n m =>
      ((mul_len_le_of_epi_for_leak (cokernel.π φ) leak).2 n m).trans (le_mul_of_one_le_left η0 (le_add_of_nonneg_right w0.le))
  have same := w.near _ fun n m => error n (Icc_subset_Icc_right (by omega) m)
  have value := has.value
  rw [w.sum] at same; rw [abs_le] at none same value ⊢; constructor <;> linarith only [none, same, value, mul_nonneg w0.le η0]

irreducible_def plateauCostConstant (r N : ℕ) (A : ℝ) : ℝ := (N + (A + 1) * (1 + weight r)) * ((N + 1) * (4 + 2 * weight r))

set_option maxHeartbeats 600000 in
theorem IsTestValue.lasts (w : IsTestValue l N 1 t σ) (blind : BlindSmallOnKilledModules N l A ℓ σ y) (A0 : 0 ≤ A) (le : N ≤ K) (dvd : z ∣ y) {F G : l.Mod} {u v}
    (a : Has K l σ (lasting z F) u η ∧ IsNearlyRegularModule l N (lasting z F) η) (b : Has K l σ (lasting z G) v η ∧ IsNearlyRegularModule l N (lasting z G) η) (f : G ⟶ F) (g : F ⟶ C) (zero : f ≫ g = 0)
    (leak : 0 ≤ ℓ ∧ ∀ n ∈ Icc 1 N, ℓ * len (F.obj (n • l.h)) ≤ η)
    (near : ∀ n ∈ Icc 1 (K + r + 1), letI c := n • l.h; len (G.obj (c + z.g)) ≤ rank (f.app (c + z.g)) + η ∧
      rank (C.act c (c + y.g) y.x) + rank (F.act (c - y.g) c y.x ≫ cokernel.π (f.app c)) ≤ 2 * rank (g.app _ ≫ C.act (c - y.g) c y.x ≫ C.act c (c + y.g) y.x) + 4 * η) :
    Has K l σ (lasting y C) (u - v) (plateauCostConstant r N A * η) := by
  obtain ⟨⟨f', left⟩, g', right⟩ := And.intro (exists_lasting (dvd_refl z) f) (exists_lasting dvd g)
  obtain ⟨ψ, fac⟩ : ∃ ψ, cokernel.π f' ≫ ψ = g' := ⟨_, cokernel.π_desc _ _ (zero_of_epi_comp (toScalarImage z G) (by rw [reassoc_of% left, right, reassoc_of% zero, zero_comp]))⟩
  have η0 := (abs_nonneg _).trans a.1.value
  have p := mul_nonneg (weight_pos r).le η0; have q := mul_nonneg N.cast_nonneg p; have o := mul_nonneg N.cast_nonneg η0
  have ex n (m : n ∈ Icc 1 (K + r + 1)) : inexact (f'.app (n • l.h)) ((cokernel.π f').app _) ≤ η := by
    replace near := (near n m).1
    generalize n • l.h = c at near
    have e : ofScalarImage z G c ≫ f.app _ = f'.app c ≫ ofScalarImage z F c := (cancel_epi ((toScalarImage z G).app c)).1 <| by
      rw [lasting_fac_assoc, ← GrMod.comp_app_assoc, left, GrMod.comp_app_assoc, lasting_fac, f.comm]
    rw [inexact, ← rank_of_epi ((cokernel.π f').app c), rank_cokernel]
    linarith only [near, e ▸ rank_sylvester (ofScalarImage z G c) (f.app _), rank_of_mono (ofScalarImage z G c), rank_comp_le_left (f'.app c) (ofScalarImage z F c)]
  have flaws n (m : n ∈ Icc 1 K) : koszulHomologyLength₃ l.ample.axes (cokernel f') (n • l.h) ≤ (2 + 2 * weight r) * η := by
    grw [flaw_le_add_of_inexact_le (η := η) f' _ (cokernel.condition f') fun k o => by rw [IsAmple.axes_h, ← add_smul]; exact ex _ (by rw [mem_Icc] at m ⊢; omega), a.1.flaw n m, b.1.flaw n m]
    linarith only
  have fair := a.2.quot (cokernel.π f') fun n m => flaws n (Icc_subset_Icc_right le m)
  have sum := w.add f' _ (cokernel.condition f') (b.2.mono le_rfl (by linarith only [p, η0])) (a.2.mono le_rfl (by linarith only [p, η0])) fair fun n m =>
    (ex n (Icc_subset_Icc_right (by omega) m)).trans (by linarith only [p, η0])
  rw [plateauCostConstant_def, mul_assoc]
  refine w.stable blind A0 le fair ⟨fun n m => (flaws n m).trans (by linarith only [q, o, η0]), ?_⟩ ψ
    (mul_len_le_of_epi_for_leak (toScalarImage z F ≫ cokernel.π f') ⟨leak.1, fun n m => (leak.2 n m).trans (by linarith only [p, q, o, η0])⟩) fun n m => ?_
  · have a := a.1.value; have b := b.1.value
    rw [abs_le] at a b sum ⊢; constructor <;> linarith only [a, b, sum, p, o, η0]
  replace near := (near n m).2
  generalize n • l.h = c at near
  have one : rank ((cokernel f').act (c - y.g) c y.x ≫ ψ.app c) = rank (g.app _ ≫ C.act (c - y.g) c y.x ≫ C.act c (c + y.g) y.x) := by
    rw [ψ.comm, ← rank_epi_comp ((toScalarImage z F ≫ cokernel.π f').app _), ← GrMod.comp_app_assoc, Category.assoc, fac, right, GrMod.comp_app_assoc, ← (toScalarImage y C).comm,
      ← Category.assoc, rank_lasting, Category.assoc]
  have two : rank ((cokernel f').act (c - y.g) c y.x) ≤ rank (F.act (c - y.g) c y.x ≫ cokernel.π (f.app c)) := by
    rw [← rank_epi_comp ((toScalarImage z F ≫ cokernel.π f').app _), ← GrMod.Hom.comm, ← cokernel.π_desc (f.app c) ((toScalarImage z F ≫ cokernel.π f').app c)
      (by rw [← GrMod.comp_app, ← reassoc_of% left, cokernel.condition, comp_zero]; rfl), ← Category.assoc]
    exact rank_comp_le_left ..
  linarith only [one, two, near, p, q, o, len_lasting y C c]

theorem Has.of_map (w : IsTestValue l N 1 t σ) (le : N ≤ K) {v} (h : Has K l σ T v η) (π : M ⟶ T) (k : ∀ n ∈ Icc 1 (K + r + 1), isoError (π.app (n • l.h)) ≤ 0) : Has K l σ M v η :=
  ⟨fun n m => by
    grw [(defect_le_add_of_isoError_le (η := 0) π fun _ _ => by rw [IsAmple.axes_h, ← add_smul]; exact k _ (by rw [mem_Icc] at m ⊢; omega)).1, h.flaw n m]; simp,
    by grw [abs_sub_le _ (σ T), w.near π fun n m => k n (Icc_subset_Icc_right (by omega) m), h.value]; simp⟩

section
variable {J : Type} [Fintype J] {D : Type*} [Category D] [Abelian D] (next : J ≃ J) {F G : J → D} (α : ∀ j, G j ⟶ F j) (β : ∀ j, G j ⟶ F (next j))

def cycleMap : ⨁ G ⟶ ⨁ F := biproduct.desc fun j => α j ≫ biproduct.ι F j - β j ≫ biproduct.ι F _

theorem cycleMap_π (j) : biproduct.π G _ ≫ α (next j) = cycleMap next α β ≫ biproduct.π F _ + biproduct.π G j ≫ β j := biproduct.hom_ext' _ _ fun i => by
  classical
  have x k : α i ≫ biproduct.ι F i ≫ biproduct.π F k = biproduct.ι G i ≫ biproduct.π G k ≫ α k := by obtain rfl | n := eq_or_ne i k; exacts [by simp, by simp [n]]
  obtain rfl | n := eq_or_ne i j
  exacts [by simp [cycleMap, x], by simp [cycleMap, x, n]]

theorem cycleMap_zero {V} {q : ⨁ F ⟶ V} : cycleMap next α β ≫ q = 0 ↔ ∀ j, α j ≫ biproduct.ι F j ≫ q = β j ≫ biproduct.ι F _ ≫ q := by
  simp [biproduct.hom_ext'_iff, cycleMap, sub_eq_zero]

theorem len_le_cycle {E : Type*} [Category E] [Abelian E] [SemiLength E] (H : D ⥤ E) [H.Additive]
    (ker : ∀ {V} (g : ∀ j, V ⟶ H.obj (G j)), (∀ j, g j ≫ H.map (β j) = g _ ≫ H.map (α _)) → ∑ j, rank (g j) ≤ η) : len (H.obj (⨁ G)) ≤ rank (H.map (cycleMap next α β)) + η := by
  specialize ker (fun j => kernel.ι (H.map (cycleMap next α β)) ≫ H.map (biproduct.π G j)) fun j => by
    rw [Category.assoc, Category.assoc, ← H.map_comp _ (α _), cycleMap_π next α β]; simp
  have k := (rank_sum_le univ _).trans ((sum_le_sum fun j _ => rank_comp_le_left _ (H.map (biproduct.ι G j))).trans ker)
  simp only [Category.assoc, ← Preadditive.comp_sum, ← H.map_comp, ← H.map_sum, biproduct.total, H.map_id, Category.comp_id] at k
  rwa [rank_of_mono, len_kernel, sub_le_iff_le_add'] at k

theorem rank_middle [SemiLength D] {T V O} (ψ : ∀ j, F j ⟶ T) (q : ∀ j, F j ⟶ O) (comm : ∀ j, α j ≫ ψ j = β j ≫ ψ _ ∧ α j ≫ q j = β j ≫ q _)
    (ker : ∀ {V} (g : ∀ j, V ⟶ G j), (∀ j, g j ≫ β j = g _ ≫ α _) → ∑ j, rank (g j) ≤ η) (e : T ⟶ T) (count : ∑ j, (len (F j) - len (G j)) ≤ rank e + δ)
    (coker : ∀ {O} (q : T ⟶ O), (∀ j, ψ j ≫ q = 0) → rank (e ≫ q) ≤ A) (g : ∀ j, V ⟶ F j) (z : ∑ j, g j ≫ ψ j = 0) : rank (∑ j, g j ≫ q j) ≤ η + δ + A := by
  rw [← biproduct.lift_desc] at z ⊢
  have u : cycleMap next α β ≫ biproduct.desc ψ = 0 := (cycleMap_zero ..).2 (by simpa using (comm · |>.1))
  have v : cycleMap next α β ≫ biproduct.desc q = 0 := (cycleMap_zero ..).2 (by simpa using (comm · |>.2))
  have a := rank_sylvester (biprod.desc (cycleMap next α β) (biproduct.lift g)) (biproduct.desc ψ)
  rw [show biprod.desc (cycleMap next α β) (biproduct.lift g) ≫ biproduct.desc ψ = 0 from biprod.hom_ext' _ _ (by simp [u]) (by rw [biprod.inr_desc_assoc, z, comp_zero])] at a
  have b := rank_frobenius biprod.inl (biprod.desc (cycleMap next α β) (biproduct.lift g)) (biproduct.desc q)
  have c := rank_comp_le_right biprod.inr (biprod.desc (cycleMap next α β) (biproduct.lift g) ≫ biproduct.desc q)
  have d := len_le_cycle next α β (𝟭 D) ker
  simp only [biprod.inl_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc, v, RamanujanBound.rank_zero, Functor.id_obj, Functor.id_map, len_biproduct, sum_sub_distrib] at a b c d count
  linarith only [a, b, c, d, count, rank_sylvester e (cokernel.π (biproduct.desc ψ)), rank_of_epi (cokernel.π (biproduct.desc ψ)), len_cokernel (biproduct.desc ψ),
    coker (cokernel.π (biproduct.desc ψ)) fun j => by rw [← biproduct.ι_desc_assoc ψ, cokernel.condition, comp_zero]]

end

set_option maxHeartbeats 800000 in
theorem IsTestValue.turns {J : Type} [Fintype J] {e} (w : IsTestValue l N 1 t σ) (blind : BlindSmallOnKilledModules N l A ℓ σ (e * e)) (A0 : 0 ≤ A) (le : N ≤ K) (dvd : z ∣ e * e) (next : J ≃ J) {F G : J → l.Mod}
    (α : ∀ j, G j ⟶ F j) (β : ∀ j, G j ⟶ F (next j)) (φ : ∀ j a, (F j).obj a ⟶ C.obj a) {Δ : Set l.G} (down : ∀ {a b x}, x ∈ l.𝒜 (b - a) → b ∈ Δ → a ∉ Δ → x = 0)
    (comm : ∀ j, ∀ b ∈ Δ, (α j).app b ≫ φ j b = (β j).app b ≫ φ _ b ∧ ∀ a, ∀ x ∈ l.𝒜 (b - a), (F j).act a b x ≫ φ j b = φ j a ≫ C.act a b x)
    (rows : ∀ n ∈ Icc 1 (K + r + 1), letI c := n • l.h; letI y := e * e; (c - e.g ∈ Δ ∧ c + y.g ∈ Δ) ∧
      (∀ {V} (g : ∀ j, V ⟶ (G j).obj (c + z.g)), (∀ j, g j ≫ (β j).app _ = g _ ≫ (α _).app _) → ∑ j, rank (g j) ≤ η) ∧
      (∀ {V} (q : C.obj (c - y.g) ⟶ V), (∀ j, φ j _ ≫ q = 0) → rank (C.act (c - y.g - e.g) _ e.x ≫ q) ≤ η) ∧
      (∀ {V O} (g : ∀ j, V ⟶ (F j).obj (c - e.g)) (q : ∀ j, (F j).obj c ⟶ O), ∑ j, g j ≫ φ j _ = 0 → (∀ j, (α j).app c ≫ q j = (β j).app c ≫ q _) →
        rank (∑ j, g j ≫ (F j).act _ c e.x ≫ q j) ≤ η) ∧
      rank (C.act c (c + y.g) y.x) + rank (C.act (c - y.g) (c - e.g) e.x) ≤ 2 * rank (C.act (c - y.g - e.g) (c + y.g) (y * y * e).x) + η)
    (fair : ∀ j, (∃ η, IsNearlyRegularModule l N (F j) η) ∧ ∃ η, IsNearlyRegularModule l N (G j) η) {u v : ℝ}
    (leak : 0 ≤ ℓ ∧ ∀ n ∈ Icc 1 N, ℓ * ∑ j, len ((F j).obj (n • l.h)) ≤ η) (little : Fintype.card J * δ ≤ η) (first : ∀ j, Has K l σ (lasting z (F j)) u δ)
    (second : ∀ j, Has K l σ (lasting z (G j)) v δ) : Has K l σ (lasting (e * e) C) (Fintype.card J * (u - v)) (plateauCostConstant r N A * η) := by
  obtain ⟨D, π, iso, zero⟩ := exists_cut C down
  obtain ⟨ψ, eq⟩ : ∃ ψ : ∀ j, F j ⟶ D, ∀ j a, (ψ j).app a = φ j a ≫ π.app a := ⟨fun j => GrMod.homMk (fun a => φ j a ≫ π.app a) fun a b x m => by
    by_cases o : b ∈ Δ
    exacts [by rw [reassoc_of% (comm j b o).2 a x m, π.comm, Category.assoc], (zero b o).eq_of_tgt ..], fun _ _ => rfl⟩
  have this a : Epi (π.app a) := (em (a ∈ Δ)).elim (fun o => have := iso a o; inferInstance) fun o => (zero a o).epi _
  have same {a b} (m : b ∈ Δ) x : rank (D.act a b x) = rank (C.act a b x) := by have := iso b m; rw [← rank_epi_comp (π.app a), ← π.comm, rank_comp_mono]
  have sum {F : J → l.Mod} {u} (fair : ∀ j, ∃ η, IsNearlyRegularModule l N (F j) η) (h : ∀ j, Has K l σ (lasting z (F j)) u δ) :
      Has K l σ (lasting z (⨁ F)) (Fintype.card J * u) η ∧ IsNearlyRegularModule l N (lasting z (⨁ F)) η := by
    obtain ⟨a, b⟩ := w.biproduct le h (fun j => (fair j).elim fun _ k => k.quot (toScalarImage z _) fun n m => (h j).flaw n (Icc_subset_Icc_right le m)) little
    have i : lasting z (⨁ F) ≅ ⨁ fun j => lasting z (F j) := (scalarImageFunctor _ z).mapBiproduct F
    replace a := a.of_map w le i.hom fun _ _ => (isoError_of_isIso _).le
    exact ⟨a, b.quot i.inv fun n m => a.flaw n (Icc_subset_Icc_right le m)⟩
  obtain ⟨p, fac⟩ := exists_lasting (dvd_refl (e * e)) π
  have each j a : φ j a ≫ π.app a = (biproduct.ι F j).app a ≫ (biproduct.desc ψ).app a := by rw [← GrMod.comp_app, biproduct.ι_desc, eq]
  rw [mul_sub]
  refine (w.lasts blind A0 le dvd (sum (fair · |>.1) first) (sum (fair · |>.2) second) (cycleMap next α β) (biproduct.desc ψ) ((cycleMap_zero ..).2 fun j => ?_)
    ⟨leak.1, fun n m => (congrArg _ ((len_congr ((GrMod.eval _ _ (n • l.h)).mapBiproduct F)).trans (len_biproduct _))).trans_le (leak.2 n m)⟩ fun n m => ?_).of_map w le p fun n m => ?_
  · rw [biproduct.ι_desc, biproduct.ι_desc]
    exact GrMod.hom_ext fun b => (em (b ∈ Δ)).elim (fun o => by simp only [GrMod.comp_app, eq, reassoc_of% (comm j b o).1]) fun o => (zero b o).eq_of_tgt ..
  swap
  · rw [isoError_eq_sub, ← rank_epi_comp ((toScalarImage _ C).app _), ← GrMod.comp_app, fac, GrMod.comp_app, rank_of_epi, len_lasting, len_lasting, same (rows n m).1.2]; linarith only
  replace rows := rows n m
  generalize n • l.h = c at rows
  obtain ⟨⟨low, high⟩, ker, coker, middle, flat⟩ := rows
  refine ⟨len_le_cycle next α β (GrMod.eval _ _ (c + z.g)) ker, ?_⟩
  have rel j : α j ≫ biproduct.ι F j = biproduct.ι G j ≫ cycleMap next α β + β j ≫ biproduct.ι F _ := by simp [cycleMap]
  generalize cycleMap next α β = f, biproduct.desc ψ = g at each rel
  have key {U V W O O' : Spaces l.c.R} (a : U ⟶ V) (g : W ⟶ V) (q : V ⟶ O) (k : V ⟶ O') :
      rank (a ≫ q) ≤ rank (g ≫ q) + rank (a ≫ cokernel.π g) ∧ rank (a ≫ q) ≤ rank (a ≫ k) + rank (kernel.ι k ≫ q) := by
    have x := rank_sylvester (a ≫ q) (cokernel.π (g ≫ q)); have y := rank_sylvester (a ≫ q) (cokernel.π (kernel.ι k ≫ q))
    rw [rank_of_epi (cokernel.π _), len_cokernel, Category.assoc] at x y
    grw [← cokernel.π_desc g (q ≫ cokernel.π (g ≫ q)) (by rw [← Category.assoc, cokernel.condition]), ← Category.assoc a, rank_comp_le_left (a ≫ cokernel.π g)] at x
    grw [← Abelian.comp_epiDesc (Abelian.coimage.π k) (q ≫ cokernel.π (kernel.ι k ≫ q)) (by
      rw [← cokernel.π_desc (kernel.ι k) (q ≫ cokernel.π (kernel.ι k ≫ q)) (by rw [← Category.assoc, cokernel.condition]), kernel.condition_assoc, zero_comp]),
      ← Category.assoc a, rank_comp_le_left (a ≫ Abelian.coimage.π k), ← rank_comp_mono (a ≫ Abelian.coimage.π k) (Abelian.factorThruCoimage k), Category.assoc, Abelian.coimage.fac] at y
    constructor <;> linarith only [x, y]
  have := iso _ low
  have total {V O a} (u : V ⟶ _) (v : _ ⟶ O) : ∑ j, u ≫ (Limits.biproduct.π F j).app a ≫ (Limits.biproduct.ι F j).app a ≫ v = u ≫ v := by
    simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp] using u ≫= sum_app F a =≫ v
  specialize coker (π.app _ ≫ cokernel.π (g.app _)) fun j => by rw [reassoc_of% each, cokernel.condition, comp_zero]
  specialize middle (fun j => kernel.ι (g.app (c - e.g)) ≫ (biproduct.π F j).app _) (fun j => (biproduct.ι F j).app c ≫ cokernel.π (f.app c)) (zero_of_comp_mono (π.app _) <| by
    simp only [Preadditive.sum_comp, Category.assoc, each, total, kernel.condition])
    fun j => by rw [← GrMod.comp_app_assoc, rel]; simp
  simp only [Category.assoc, GrMod.Hom.comm_assoc, total] at middle
  have x := (key (D.act (c - (e * e).g - e.g) _ e.x) (g.app _) (D.act (c - (e * e).g) c (e * e).x ≫ D.act c (c + (e * e).g) (e * e).x) (𝟙 _)).1
  have y := (key ((⨁ F).act (c - (e * e).g) (c - e.g) e.x) (𝟙 _) ((⨁ F).act _ c e.x ≫ cokernel.π (f.app c)) (g.app _)).2
  rw [π.comm_assoc, rank_epi_comp] at coker
  rw [D.act_comp (by simpa using (e * e).mem)] at x ⊢
  rw [D.act_comp (by simpa using e.mem), same high] at x
  grw [GrMod.act_comp_assoc _ (by simpa using e.mem), g.comm, rank_comp_le_right (g.app _), same low] at y
  rw [same high]; linarith! only [x, y, coker, middle, flat]

end FormsAsCovers.Summit.Far.Line
