import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Colimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
section

open CategoryTheory CategoryTheory.Abelian Limits
universe w v u
namespace PerfectRingCohomology.E
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {G : A}
def Spl (S : Set (G ⟶ G)) : Prop := ∀ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, s = a ≫ b
def K (S : Set (G ⟶ G)) (N : A) (q : ℕ) : Prop :=
  ∀ s ∈ S, ∀ y : Ext.{w} N G q, y.comp (Ext.mk₀ s) (add_zero q) = 0
variable {S : Set (G ⟶ G)}
theorem cc {N : A} {q : ℕ} (y : Ext.{w} N G q) (a b : G ⟶ G) :
    y.comp (Ext.mk₀ (a ≫ b)) (add_zero q) =
      (y.comp (Ext.mk₀ a) (add_zero q)).comp (Ext.mk₀ b) (add_zero q) := by
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
theorem K.proj (N : A) [Projective N] (q : ℕ) : K.{w} S N (q + 1) := fun _ _ _ =>
  Ext.eq_zero_of_projective _
theorem K.zero {N : A} (h : IsZero N) (q : ℕ) : K.{w} S N q := fun _ _ y => by
  rw [← Ext.mk₀_id_comp y, h.eq_of_src (𝟙 N) 0]; simp
theorem K0 {N : A} : K.{w} S N 0 ↔ ∀ s ∈ S, ∀ φ : N ⟶ G, φ ≫ s = 0 := by
  refine ⟨fun h s hs φ => ?_, fun h s hs y => ?_⟩
  · have := h s hs (Ext.mk₀ φ)
    rwa [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at this
  · obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀, h s hs, Ext.mk₀_zero]
section
variable (hS : Spl S) {T : ShortComplex A} (hT : T.ShortExact)
include hS hT
theorem k2 {q : ℕ} (h1 : K.{w} S T.X₁ q) (h3 : K.{w} S T.X₃ q) : K.{w} S T.X₂ q := by
  intro s hs y
  obtain ⟨a, ha, b, hb, rfl⟩ := hS s hs
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ hT G (y.comp (Ext.mk₀ a) (add_zero q)) (by
    rw [← Ext.comp_assoc_of_third_deg_zero]; exact h1 a ha _)
  rw [cc, ← hx, Ext.comp_assoc_of_third_deg_zero, h3 b hb, Ext.comp_zero]
theorem k3 {q : ℕ} (h1 : K.{w} S T.X₁ q) (h2 : K.{w} S T.X₂ (q + 1)) : K.{w} S T.X₃ (q + 1) := by
  intro s hs y
  obtain ⟨a, ha, b, hb, rfl⟩ := hS s hs
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hT G (y.comp (Ext.mk₀ a) (add_zero _)) (by
    rw [← Ext.comp_assoc_of_third_deg_zero]; exact h2 a ha _) (add_comm 1 q)
  rw [cc, ← hx, Ext.comp_assoc_of_third_deg_zero, h1 b hb, Ext.comp_zero]
theorem k1 {q : ℕ} (h2 : K.{w} S T.X₂ q) (h3 : K.{w} S T.X₃ (q + 1)) : K.{w} S T.X₁ q := by
  intro s hs y
  obtain ⟨a, ha, b, hb, rfl⟩ := hS s hs
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hT G (y.comp (Ext.mk₀ a) (add_zero _))
    (add_comm 1 q) (by rw [← Ext.comp_assoc_of_third_deg_zero]; exact h3 a ha _)
  rw [cc, ← hx, Ext.comp_assoc_of_third_deg_zero, h2 b hb, Ext.comp_zero]
theorem k31 (h1 : ∀ s ∈ S, ∀ φ : T.X₁ ⟶ G, ∃ ψ, φ ≫ s = T.f ≫ ψ) (h2 : K.{w} S T.X₂ 1) :
    K.{w} S T.X₃ 1 := by
  intro s hs y
  obtain ⟨a, ha, b, hb, rfl⟩ := hS s hs
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hT G (y.comp (Ext.mk₀ a) (add_zero _)) (by
    rw [← Ext.comp_assoc_of_third_deg_zero]; exact h2 a ha _) (add_zero 1)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  obtain ⟨ψ, h⟩ := h1 b hb φ
  rw [cc, ← hx, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, hT.extClass_comp, Ext.zero_comp]
omit hS in
theorem k13 (h3 : K.{w} S T.X₃ 1) : ∀ s ∈ S, ∀ φ : T.X₁ ⟶ G, ∃ ψ, φ ≫ s = T.f ≫ ψ := by
  intro s hs φ
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hT G (Ext.mk₀ (φ ≫ s)) (add_zero 1) (by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]; exact h3 s hs _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [Ext.mk₀_comp_mk₀] at hx
  exact ⟨ψ, ((Ext.mk₀_bijective _ _).1 hx).symm⟩
end
theorem K0.epi {N N' : A} (f : N ⟶ N') [Epi f] (h : K.{w} S N 0) : K.{w} S N' 0 :=
  K0.2 fun s hs φ => by rw [← cancel_epi f, ← Category.assoc, K0.1 h s hs, comp_zero]

section
variable {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0}
noncomputable abbrev syz (w : f ≫ g = 0) : ShortComplex A :=
  ShortComplex.mk (cokernel.desc f g w) (cokernel.π g) (by
    rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc, cokernel.condition, comp_zero])
omit [HasExt A] in
theorem syz_shortExact (h : (ShortComplex.mk f g w).Exact) : (syz w).ShortExact where
  mono_f := (ShortComplex.exact_iff_mono_cokernel_desc _).1 h
  exact := ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
    ⟨cokernel.desc _ k (by
      rw [← cokernel.π_desc f g w, Category.assoc, hk, comp_zero]), cokernel.π_desc _ _ _⟩)
theorem ext_one_cokernel_killed_of_factor (hS : Spl S) (h : (ShortComplex.mk f g w).Exact)
    (h1 : ∀ s ∈ S, ∀ φ : Y ⟶ G, f ≫ φ = 0 → ∃ ψ, φ ≫ s = g ≫ ψ) (hP : K.{w} S Z 1) :
    K.{w} S (cokernel g) 1 := by
  refine k31 hS (syz_shortExact h) (fun s hs φ => ?_) hP
  obtain ⟨ψ, e⟩ := h1 s hs (cokernel.π _ ≫ φ) (by simp)
  refine ⟨ψ, ?_⟩
  rw [← cancel_epi (cokernel.π f)]
  simpa using e
theorem factor_of_ext_one_cokernel_killed (h : (ShortComplex.mk f g w).Exact) (h3 : K.{w} S (cokernel g) 1) :
    ∀ s ∈ S, ∀ φ : Y ⟶ G, f ≫ φ = 0 → ∃ ψ, φ ≫ s = g ≫ ψ := fun s hs φ e => by
  obtain ⟨ψ, e'⟩ := k13 (syz_shortExact h) h3 s hs (cokernel.desc _ φ e)
  exact ⟨ψ, by simpa using cokernel.π f ≫= e'⟩
theorem ks0 (h : ∀ s ∈ S, ∀ φ : Y ⟶ G, f ≫ φ = 0 → φ ≫ s = 0) : K.{w} S (cokernel f) 0 :=
  K0.2 fun s hs φ => by
    rw [← cancel_epi (cokernel.π f), ← Category.assoc, h s hs _ (by simp), comp_zero]
end
omit [HasExt A] in
theorem shortExact_cokernel_of_mono {X Y : A} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (by simp)).ShortExact where
  exact := ShortComplex.exact_cokernel f
omit [HasExt A] in
theorem shortExact_kernel_of_epi {X Y : A} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.mk (kernel.ι f) f (by simp)).ShortExact where
  exact := ShortComplex.exact_kernel f

structure ExactChainComplex (A : Type u) [Category.{v} A] [Abelian A] where
  P : ℕ → A
  d : ∀ n, P (n + 1) ⟶ P n
  dd : ∀ n, d (n + 1) ≫ d n = 0
  ex : ∀ n, (ShortComplex.mk _ _ (dd n)).Exact
structure ExactChainComplex.HomExactUpTo (R : ExactChainComplex A) (S : Set (G ⟶ G)) : Prop where
  h0 : ∀ s ∈ S, ∀ φ : R.P 0 ⟶ G, R.d 0 ≫ φ = 0 → φ ≫ s = 0
  h1 : ∀ n, ∀ s ∈ S, ∀ φ : R.P (n + 1) ⟶ G, R.d (n + 1) ≫ φ = 0 → ∃ ψ, φ ≫ s = R.d n ≫ ψ
namespace ExactChainComplex
variable {R : ExactChainComplex A}
theorem k_succ (hS : Spl S) (h : R.HomExactUpTo S) (i : ℕ) : ∀ n, K.{w} S (R.P n) (i + 1) →
    (∀ k < i, ∀ m, K.{w} S (R.P m) (k + 1)) → K.{w} S (cokernel (R.d n)) (i + 1) := by
  induction i with
  | zero => exact fun n a _ => ext_one_cokernel_killed_of_factor hS (R.ex n) (h.h1 n) a
  | succ i ih =>
    exact fun n a b => k3 hS (syz_shortExact (R.ex n))
      (ih (n + 1) (b i (by omega) _) fun k hk => b k (by omega)) a
theorem k_all (hS : Spl S) (h : R.HomExactUpTo S) [∀ n, Projective (R.P n)] :
    ∀ q, K.{w} S (cokernel (R.d 0)) q
  | 0 => ks0 h.h0
  | q + 1 => k_succ hS h q 0 (K.proj _ _) fun _ _ _ => K.proj _ _
theorem hex (hS : Spl S) [∀ n, Projective (R.P n)] (h : ∀ q, K.{w} S (cokernel (R.d 0)) q) :
    R.HomExactUpTo S := by
  have a : ∀ n q, K.{w} S (cokernel (R.d n)) (q + 1) := by
    intro n
    induction n with
    | zero => exact fun q => h _
    | succ n ih => exact fun q => k1 hS (syz_shortExact (R.ex n)) (K.proj (R.P n) _) (ih _)
  refine ⟨fun s hs φ e => ?_, fun n => factor_of_ext_one_cokernel_killed (R.ex n) (a n 0)⟩
  rw [← cokernel.π_desc _ φ e, Category.assoc, K0.1 (h 0) s hs, comp_zero]
theorem cartan (hS : Spl S) (h : R.HomExactUpTo S) [Epi (R.d 0)] [Projective (R.P 1)] (i : ℕ)
    (b : ∀ k < i, ∀ m, K.{w} S (R.P m) (k + 1)) : K.{w} S (R.P 0) (i + 1) :=
  k2 hS (syz_shortExact (R.ex 0)) (k_succ hS h i 1 (K.proj _ _) b)
    (K.zero (isZero_cokernel_of_epi (R.d 0)) _)
end ExactChainComplex

theorem k_two (hS : Spl S) {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} [Mono f]
    (h : (ShortComplex.mk f g w).Exact) [Projective X] [Projective Y] [Projective Z]
    (h0 : ∀ s ∈ S, ∀ φ : Z ⟶ G, g ≫ φ = 0 → φ ≫ s = 0)
    (h1 : ∀ s ∈ S, ∀ φ : Y ⟶ G, f ≫ φ = 0 → ∃ ψ, φ ≫ s = g ≫ ψ)
    (h2 : ∀ s ∈ S, ∀ φ : X ⟶ G, ∃ ψ, φ ≫ s = f ≫ ψ) : ∀ q, K.{w} S (cokernel g) q
  | 0 => ks0 h0
  | 1 => ext_one_cokernel_killed_of_factor hS h h1 (K.proj _ _)
  | 2 => k3 hS (syz_shortExact h) (k31 hS (shortExact_cokernel_of_mono f) h2 (K.proj Y _)) (K.proj Z _)
  | q + 3 => k3 hS (syz_shortExact h) (k3 hS (shortExact_cokernel_of_mono f) (K.proj X q) (K.proj Y _)) (K.proj Z _)

omit [HasExt A] in
theorem proj_sigma {I : Type*} [HasCoproductsOfShape I A] (N : I → A) [∀ i, Projective (N i)] :
    Projective (∐ N) := ⟨fun f e _ => ⟨Sigma.desc fun i => Projective.factorThru (Sigma.ι N i ≫ f) e,
      Sigma.hom_ext _ _ fun i => by simp⟩⟩
theorem k_sigma (hS : Spl S) [EnoughProjectives A] {I : Type*} [HasCoproductsOfShape I A]
    [HasExactColimitsOfShape (Discrete I) A] (q : ℕ) :
    ∀ N : I → A, (∀ i, K.{w} S (N i) q) → K.{w} S (∐ N) q := by
  have se : ∀ N : I → A, ∃ w, (ShortComplex.mk (Limits.Sigma.map fun i => kernel.ι (Projective.π (N i)))
      (Limits.Sigma.map fun i => Projective.π (N i)) w).ShortExact := fun N => by
    refine ⟨Sigma.hom_ext _ _ fun i => by simp, ?_⟩
    have : Mono (Limits.Sigma.map fun i => kernel.ι (Projective.π (N i))) := by
      let α : Discrete.functor (fun i => kernel (Projective.π (N i))) ⟶
          Discrete.functor (fun i => Projective.over (N i)) :=
        Discrete.natTrans fun i => kernel.ι (Projective.π (N i.as))
      have : ∀ i, Mono (α.app i) := fun i => inferInstanceAs (Mono (kernel.ι _))
      have := NatTrans.mono_of_mono_app α
      exact inferInstanceAs (Mono (colim.map α))
    refine ⟨ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
      ⟨Sigma.desc fun i => Abelian.epiDesc (Projective.π (N i)) (Sigma.ι (fun i => Projective.over (N i)) i ≫ k)
        (by simpa using Sigma.ι (fun i => kernel (Projective.π (N i))) i ≫= hk), Sigma.hom_ext _ _ fun i => by simp⟩)⟩
  induction q using Nat.twoStepInduction with
  | zero =>
    exact fun N h => K0.2 fun s hs φ => Sigma.hom_ext _ _ fun i => by
      rw [← Category.assoc, K0.1 (h i) s hs, comp_zero]
  | one =>
    intro N h
    obtain ⟨w, e⟩ := se N
    refine k31 hS e (fun s hs φ => ?_) (@K.proj _ _ _ _ _ _ _ (proj_sigma _) _)
    choose ψ hψ using fun i => k13 (shortExact_kernel_of_epi (Projective.π (N i))) (h i) s hs 
      (Sigma.ι (fun i => kernel (Projective.π (N i))) i ≫ φ)
    exact ⟨Sigma.desc ψ, Sigma.hom_ext _ _ fun i => by simpa using hψ i⟩
  | more q _ ih =>
    intro N h
    obtain ⟨w, e⟩ := se N
    exact k3 hS e (ih _ fun i => k1 hS (shortExact_kernel_of_epi (Projective.π (N i))) (K.proj (Projective.over _) _) (h i))
      (@K.proj _ _ _ _ _ _ _ (proj_sigma _) _)
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function
namespace PerfectRingCohomology.E
noncomputable section
variable {C : Type 1} [Category.{0} C]
theorem exact_of_app (S : ShortComplex (Fab C)) (h : ∀ c y, S.g.app c y = 0 → ∃ x, S.f.app c x = y) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun c => IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj c)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact (ShortComplex.ab_exact_iff _).2 (h c)
theorem mono_iff {P₁ P₂ : Fab C} (f : P₁ ⟶ P₂) : Mono f ↔ ∀ c, Injective (f.app c) := by
  rw [NatTrans.mono_iff_mono_app]; exact forall_congr' fun c => AddCommGrpCat.mono_iff_injective _
theorem epi_iff {P₁ P₂ : Fab C} (f : P₁ ⟶ P₂) : Epi f ↔ ∀ c, Surjective (f.app c) := by
  rw [NatTrans.epi_iff_epi_app]; exact forall_congr' fun c => AddCommGrpCat.epi_iff_surjective _
variable {h h' : C ⥤ Type} {N N' : Fab C}
def gen {c : C} (z : h.obj c) : (FreeAbelianFunctor.obj h).obj c := FreeAbelianGroup.of (ULift.up z)
theorem gen_map {c c' : C} (a : c ⟶ c') (z : h.obj c) :
    (FreeAbelianFunctor.obj h).map a (gen z) = gen (h.map a z) := rfl
theorem map_gen (u : h ⟶ h') {c : C} (z : h.obj c) : (FreeAbelianFunctor.map u).app c (gen z) = gen (u.app c z) := rfl
theorem add_ext {c : C} {M : Type*} [AddCommGroup M] {f g : (FreeAbelianFunctor.obj h).obj c →+ M}
    (e : ∀ z, f (gen z) = g (gen z)) : f = g := FreeAbelianGroup.lift_ext _ _ fun z => e z.down
def lft {c : C} {M : Type*} [AddCommGroup M] (f : h.obj c → M) : (FreeAbelianFunctor.obj h).obj c →+ M :=
  FreeAbelianGroup.lift fun z : ULift.{1} (h.obj c) => f z.down
theorem freeAbelianLift_gen {c : C} {M : Type*} [AddCommGroup M] (f : h.obj c → M) (z : h.obj c) :
    lft f (gen z) = f z := FreeAbelianGroup.lift_apply_of _ _
theorem freeAbelianFunctor_hom_ext₂ {φ ψ : FreeAbelianFunctor.obj h ⟶ N} (e : ∀ c z, φ.app c (gen z) = ψ.app c (gen z)) : φ = ψ :=
  NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (add_ext (e c)))
def ofFam (f : ∀ c, h.obj c → N.obj c)
    (nat : ∀ {c c'} (a : c ⟶ c') z, f c' (h.map a z) = N.map a (f c z)) : FreeAbelianFunctor.obj h ⟶ N where
  app c := AddCommGrpCat.ofHom (lft (f c))
  naturality c c' a := AddCommGrpCat.hom_ext (add_ext fun z => by
    change lft (f c') (gen (h.map a z)) = N.map a (lft (f c) (gen z))
    rw [freeAbelianLift_gen, freeAbelianLift_gen, nat])
theorem ofFam_gen (f : ∀ c, h.obj c → N.obj c) (nat) (c : C) (z : h.obj c) :
    (ofFam f nat).app c (gen z) = f c z := freeAbelianLift_gen _ _
theorem nat_gen (φ : FreeAbelianFunctor.obj h ⟶ N) {c c' : C} (a : c ⟶ c') (z : h.obj c) :
    φ.app c' (gen (h.map a z)) = N.map a (φ.app c (gen z)) :=
  NatTrans.naturality_apply φ a (gen z)
def Univ {c : C} (z : h.obj c) : Prop := ∀ c' (y : h.obj c'), ∃! a : c ⟶ c', h.map a z = y
theorem Univ.ex {c : C} {z : h.obj c} (u : Univ z) (x : N.obj c) :
    ∃ φ : FreeAbelianFunctor.obj h ⟶ N, φ.app c (gen z) = x := by
  choose a ha hu using u
  refine ⟨ofFam (fun c' y => N.map (a c' y) x) fun b y => ?_, ?_⟩
  · rw [← hu _ _ (a _ y ≫ b) (by simp [ha])]; simp
  · rw [ofFam_gen, ← hu _ _ (𝟙 c) (by simp)]; simp
theorem Univ.ext {c : C} {z : h.obj c} (u : Univ z) {φ ψ : FreeAbelianFunctor.obj h ⟶ N}
    (e : φ.app c (gen z) = ψ.app c (gen z)) : φ = ψ := freeAbelianFunctor_hom_ext₂ fun c' y => by
  obtain ⟨a, rfl, -⟩ := u c' y
  rw [nat_gen, nat_gen, e]
theorem Univ.proj {c : C} {z : h.obj c} (u : Univ z) : Projective (FreeAbelianFunctor.obj h) := ⟨fun f e _ => by
  obtain ⟨x, hx⟩ := (epi_iff e).1 inferInstance c (f.app c (gen z))
  obtain ⟨φ, hφ⟩ := u.ex x
  exact ⟨φ, u.ext (by rw [← hx, ← hφ]; rfl)⟩⟩
abbrev hc (c : C) : C ⥤ Type := coyoneda.obj (Opposite.op c)
theorem univ_hc (c : C) : Univ (h := hc c) (c := c) (𝟙 c) := fun _ y =>
  ⟨y, Category.id_comp y, fun _ e => (Category.id_comp _).symm.trans e⟩
instance : EnoughProjectives (Fab C) := ⟨fun N => by
  choose φ hφ using fun i : Σ c, N.obj c => (univ_hc i.1).ex i.2
  have := fun i : Σ c, N.obj c => (univ_hc i.1).proj
  exact ⟨{ p := ∐ fun i : Σ c, N.obj c => FreeAbelianFunctor.obj (hc i.1)
           projective := proj_sigma _
           f := Sigma.desc φ
           epi := (epi_iff _).2 fun c x => ⟨(Sigma.ι (fun i : Σ c, N.obj c => FreeAbelianFunctor.obj (hc i.1))
              ⟨c, x⟩).app c (gen (𝟙 c)), by
             refine Eq.trans ?_ (hφ ⟨c, x⟩); rw [← Sigma.ι_desc φ ⟨c, x⟩]; rfl⟩ }⟩⟩
def Van (V : C → Prop) (N : Fab C) : Prop := ∀ c, V c → IsZero (N.obj c)
variable {V W : C → Prop}
theorem Van.mono (f : N ⟶ N') [Mono f] (h : Van V N') : Van V N := fun c hc =>
  (h c hc).of_mono (f.app c)
theorem Van.coker (f : N ⟶ N') (h : ∀ c, V c → Surjective (f.app c)) : Van V (cokernel f) := by
  intro c hc
  have := (AddCommGrpCat.epi_iff_surjective _).2 (h c hc)
  refine IsZero.of_epi_eq_zero ((cokernel.π f).app c) ?_
  rw [← cancel_epi (f.app c), ← NatTrans.comp_app, cokernel.condition]; simp
theorem Van.sigma {I : Type 1} (Q : I → Fab C) (h : ∀ i, Van V (Q i)) : Van V (∐ Q) := by
  intro c hc
  rw [IsZero.iff_id_eq_zero]
  refine (isColimitOfPreserves ((evaluation _ _).obj c) (colimit.isColimit _)).hom_ext fun i => ?_
  exact (h i.as c hc).eq_of_src _ _
variable {G : Fab C} {S : Set (G ⟶ G)}
def Cov (S : Set (G ⟶ G)) (V : C → Prop) : Prop := ∀ q N, Van V N → K.{2} S N q
theorem cov_top : Cov S fun _ => True := fun q _ h => K.zero (Functor.isZero _ fun c => h c trivial) q
theorem Cov.mono (h : Cov S V) (e : ∀ c, V c → W c) : Cov S W := fun q N hN =>
  h q N fun c hc => hN c (e c hc)
theorem Cov.trans (hS : Spl S) (hW : Cov S W)
    (h : ∀ c, W c → ∃ Q, Van V Q ∧ (∀ q, K.{2} S Q q) ∧
      ∀ N, Van V N → ∀ x : N.obj c, ∃ (φ : Q ⟶ N) (y : Q.obj c), φ.app c y = x) : Cov S V := by
  choose Q hV hK hx using h
  have key : ∀ N, Van V N → ∃ (M : Fab C) (f : M ⟶ N), Van V M ∧ (∀ q, K.{2} S M q) ∧
      ∀ c, W c → Surjective (f.app c) := fun N hN => by
    choose φ y e using fun i : Σ c : Subtype W, N.obj c.1 => hx i.1.1 i.1.2 N hN i.2
    refine ⟨∐ fun i : Σ c : Subtype W, N.obj c.1 => Q i.1.1 i.1.2, Sigma.desc φ,
      Van.sigma _ fun i => hV _ _, fun q => k_sigma hS q _ fun i => hK _ _ q, fun c hc x => ?_⟩
    refine ⟨(Sigma.ι (fun i : Σ c : Subtype W, N.obj c.1 => Q i.1.1 i.1.2) ⟨⟨c, hc⟩, x⟩).app c
      (y ⟨⟨c, hc⟩, x⟩), ?_⟩
    refine Eq.trans ?_ (e ⟨⟨c, hc⟩, x⟩); rw [← Sigma.ι_desc φ ⟨⟨c, hc⟩, x⟩]; rfl
  have ex : ∀ {M N : Fab C} (f : M ⟶ N), (ShortComplex.mk _ _ (kernel.condition f)).Exact :=
    fun f => ShortComplex.exact_kernel f
  intro q
  induction q with
  | zero =>
    intro N hN
    obtain ⟨M, f, -, b, c⟩ := key N hN
    exact k2 hS (syz_shortExact (ex f)) (K0.epi (cokernel.π _) (b 0)) (hW _ _ (Van.coker f c))
  | succ q ih =>
    intro N hN
    obtain ⟨M, f, a, b, c⟩ := key N hN
    exact k2 hS (syz_shortExact (ex f)) (k3 hS (shortExact_cokernel_of_mono (kernel.ι f)) (ih _ (a.mono (kernel.ι f))) (b _))
      (hW _ _ (Van.coker f c))
theorem Cov.trans' (hS : Spl S) (hW : Cov S W)
    (h : ∀ c, W c → ∃ (h : C ⥤ Type) (z : h.obj c) (P : Fab C) (d : P ⟶ FreeAbelianFunctor.obj h), Univ z ∧
      (∀ c, V c → Surjective (d.app c)) ∧ (∀ q, K.{2} S (cokernel d) q) ∧
      ∀ N, Van V N → ∀ φ : P ⟶ N, φ = 0) : Cov S V := by
  refine hW.trans hS fun c hc => ?_
  obtain ⟨h, z, P, d, u, a, b, e⟩ := h c hc
  refine ⟨cokernel d, Van.coker d a, b, fun N hN x => ?_⟩
  obtain ⟨φ, hφ⟩ := u.ex x
  refine ⟨cokernel.desc d φ (e N hN _), (cokernel.π d).app c (gen z), ?_⟩
  rw [← hφ]; conv_rhs => rw [← cokernel.π_desc d φ (e N hN _)]
  rfl
theorem Van.hom (hV : ∀ c, h.obj c → V c) (hN : Van V N) (φ : FreeAbelianFunctor.obj h ⟶ N) : φ = 0 :=
  freeAbelianFunctor_hom_ext₂ fun c z => by rw [(hN c (hV c z)).eq_of_tgt (φ.app c) ((0 : FreeAbelianFunctor.obj h ⟶ N).app c)]
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
theorem alt_zero {M : Type*} [AddCommGroup M] {n : ℕ} (f : (Fin n → Fin (n + 2)) → M) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ (i + j : ℕ) • f (fun k => i.succAbove (j.succAbove k)) = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun a _ => (a.1.succAbove a.2, a.2.predAbove a.1)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro a _
    simp only [Fin.neg_one_pow_succAbove_add_predAbove, Fin.succAbove_succAbove_succAbove_predAbove,
      neg_smul, add_neg_cancel]
  · intro a _ _ h
    exact Fin.succAbove_ne _ _ (congrArg Prod.fst h)
  · intro a _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
variable {C : Type 1} [Category.{0} C]
structure Rel (h k : C ⥤ Type) where
  r : ∀ c, h.obj c → k.obj c → Prop
  hr : ∀ {c c'} (a : c ⟶ c') z y, r c z y → r c' (h.map a z) (k.map a y)
variable {h k : C ⥤ Type} (ρ : Rel h k)
def Rel.N (n : ℕ) : C ⥤ Type where
  obj c := {q : h.obj c × (Fin n → k.obj c) // ∀ i, ρ.r c q.1 (q.2 i)}
  map a := TypeCat.ofHom fun q => ⟨(h.map a q.1.1, fun i => k.map a (q.1.2 i)),
    fun i => ρ.hr a _ _ (q.2 i)⟩
  map_id c := by ext q <;> simp
  map_comp a b := by ext q <;> simp
def Rel.res {m n : ℕ} (α : Fin m → Fin n) : ρ.N n ⟶ ρ.N m where
  app c := TypeCat.ofHom fun q => ⟨(q.1.1, fun i => q.1.2 (α i)), fun i => q.2 _⟩
def Rel.d (n : ℕ) : FreeAbelianFunctor.obj (ρ.N (n + 1)) ⟶ FreeAbelianFunctor.obj (ρ.N n) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianFunctor.map (ρ.res i.succAbove)
theorem sum_app {N N' : Fab C} {ι : Type} [Fintype ι] (a : ι → ℤ) (f : ι → (N ⟶ N')) (c : C)
    (x : N.obj c) : (∑ i, a i • f i).app c x = ∑ i, a i • (f i).app c x :=
  map_sum (AddMonoidHom.mk' (fun f : N ⟶ N' => f.app c x) fun _ _ => rfl) _ _ |>.trans
    (Finset.sum_congr rfl fun _ _ =>
      map_zsmul (AddMonoidHom.mk' (fun f : N ⟶ N' => f.app c x) fun _ _ => rfl) _ _)
theorem Rel.d_gen {n : ℕ} {c : C} (q : (ρ.N (n + 1)).obj c) : (ρ.d n).app c (gen q) =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • gen ((ρ.res i.succAbove).app c q) :=
  sum_app _ _ _ _
theorem Rel.dd (n : ℕ) : ρ.d (n + 1) ≫ ρ.d n = 0 := freeAbelianFunctor_hom_ext₂ fun c q => by
  change (ρ.d n).app c ((ρ.d (n + 1)).app c (gen q)) = 0
  simp only [Rel.d_gen, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  exact alt_zero fun α => gen ((ρ.res α).app c q)
open Classical in
def Rel.H (n : ℕ) (c : C) : (FreeAbelianFunctor.obj (ρ.N n)).obj c →+ (FreeAbelianFunctor.obj (ρ.N (n + 1))).obj c :=
  lft fun q => if e : ∃ y, ρ.r c q.1.1 y then
    gen (h := ρ.N (n + 1)) ⟨(q.1.1, Fin.cons e.choose q.1.2), fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact e.choose_spec
      · exact q.2 i⟩ else 0
theorem Rel.dH0 (c : C) (q : (ρ.N 0).obj c) (e : ∃ y, ρ.r c q.1.1 y) :
    (ρ.d 0).app c (ρ.H 0 c (gen q)) = gen q := by
  rw [Rel.H, freeAbelianLift_gen, dif_pos e, Rel.d_gen]
  simp only [Nat.reduceAdd, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact congrArg gen (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))
theorem Rel.dH (n : ℕ) (c : C) (x : (FreeAbelianFunctor.obj (ρ.N (n + 1))).obj c) :
    (ρ.d (n + 1)).app c (ρ.H (n + 1) c x) + ρ.H n c ((ρ.d n).app c x) = x := by
  have := add_ext (h := ρ.N (n + 1)) (c := c)
    (f := ((ρ.d (n + 1)).app c).hom.comp (ρ.H (n + 1) c) + (ρ.H n c).comp ((ρ.d n).app c).hom)
    (g := AddMonoidHom.id _) fun q => by
      have e : ∃ y, ρ.r c q.1.1 y := ⟨_, q.2 0⟩
      change (ρ.d (n + 1)).app c (ρ.H (n + 1) c (gen q)) + ρ.H n c ((ρ.d n).app c (gen q)) = gen q
      rw [Rel.H, freeAbelianLift_gen, dif_pos e, Rel.d_gen, Rel.d_gen, Fin.sum_univ_succ, map_sum, add_assoc,
        ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
      · rfl
      · intro i _
        rw [map_zsmul, Rel.H, freeAbelianLift_gen, dif_pos (show ∃ y, ρ.r c ((ρ.res i.succAbove).app c q).1.1 y from e),
          Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero]
        refine congrArg (fun z => _ • gen z) (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
        refine Fin.cases ?_ (fun j => ?_) j <;>
          simp [Rel.res, Fin.succ_succAbove_succ]
  exact DFunLike.congr_fun this x
def Rel.rs : ExactChainComplex (Fab C) where
  P n := FreeAbelianFunctor.obj (ρ.N n)
  d := ρ.d
  dd := ρ.dd
  ex n := exact_of_app _ fun c y e => ⟨ρ.H (n + 1) c y, by
    have := ρ.dH n c y
    rwa [show (ρ.d n).app c y = 0 from e, map_zero, add_zero] at this⟩
theorem Rel.surj (c : C) (e : ∀ z, ∃ y, ρ.r c z y) : Surjective ((ρ.d 0).app c) := fun x => by
  have := add_ext (h := ρ.N 0) (c := c) (f := ((ρ.d 0).app c).hom.comp (ρ.H 0 c))
    (g := AddMonoidHom.id _) fun q => ρ.dH0 c q (e _)
  exact ⟨_, DFunLike.congr_fun this x⟩
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable (p) in
structure Cos where
  A : ℕ → Pf p
  δ : ∀ n, Fin (n + 1) → (A n ⟶ A (n + 1))
def Cos.d (X : Cos p) (F : Pf p ⥤ ModuleCat.{0} R) (n : ℕ) : F.obj (X.A n) →ₗ[R] F.obj (X.A (n + 1)) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (F.map (X.δ n i)).hom
theorem Cos.d_apply (X : Cos p) (F : Pf p ⥤ ModuleCat.{0} R) (n : ℕ) (z : F.obj (X.A n)) :
    X.d F n z = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.map (X.δ n i) z := by
  simp [Cos.d, LinearMap.sum_apply]
structure Cos.CosimplicialExactUpTo (X : Cos p) (F : Pf p ⥤ ModuleCat.{0} R) (S : Set R) : Prop where
  h0 : ∀ s ∈ S, ∀ z, X.d F 0 z = 0 → s • z = 0
  h1 : ∀ n, ∀ s ∈ S, ∀ z, X.d F (n + 1) z = 0 → ∃ w, X.d F n w = s • z
structure Rep {B Y D : Pf p} (u : B ⟶ Y) (b : B ⟶ D) extends Cos p where
  x : ∀ n, D ⟶ A n
  y : ∀ n, Fin n → (Y ⟶ A n)
  w : ∀ n i, u ≫ y n i = b ≫ x n
  univ : ∀ n (E : Pf p), E.IsTiltParameterTorsionFree → ∀ (x' : D ⟶ E) (y' : Fin n → (Y ⟶ E)), (∀ i, u ≫ y' i = b ≫ x') →
    ∃! a : A n ⟶ E, x n ≫ a = x' ∧ ∀ i, y n i ≫ a = y' i
  hx : ∀ n i, x n ≫ δ n i = x (n + 1)
  hy : ∀ n i j, y n j ≫ δ n i = y (n + 1) (i.succAbove j)
def EveryElementIsProduct (S : Set R) : Prop := ∀ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, s = a * b
theorem EveryElementIsProduct.three {S : Set R} (h : EveryElementIsProduct S) {s : R} (hs : s ∈ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, s = a * b * c := by
  obtain ⟨a', ha', c, hc, rfl⟩ := h s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := h a' ha'
  exact ⟨a, ha, b, hb, c, hc, rfl⟩
section
variable {C : Type 1} [Category.{0} C]
def sc (G : C ⥤ ModuleCat.{0} R) (r : R) : (ab R).obj G ⟶ (ab R).obj G := (ab R).map (r • 𝟙 G)
theorem sc_mul (G : C ⥤ ModuleCat.{0} R) (a b : R) : sc G (a * b) = sc G a ≫ sc G b := by
  rw [sc, sc, sc, ← Functor.map_comp]; simp [mul_smul, smul_comm a b]
theorem EveryElementIsProduct.spl {S : Set R} (h : EveryElementIsProduct S) (G : C ⥤ ModuleCat.{0} R) : Spl (sc G '' S) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h s hs
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, sc_mul _ _ _⟩
structure Fam (π : C ⥤ Pf p) (h : C ⥤ Type) (D : Pf p) where
  e : ∀ c, h.obj c → (D ⟶ π.obj c)
  nat : ∀ {c c'} (a : c ⟶ c') z, e c' (h.map a z) = e c z ≫ π.map a
variable {π : C ⥤ Pf p} {h : C ⥤ Type} {B Y D : Pf p} (F : Pf p ⥤ ModuleCat.{0} R)
def Fam.j (f : Fam π h D) (w : F.obj D) : FreeAbelianFunctor.obj h ⟶ (ab R).obj (π ⋙ F) :=
  ofFam (fun c z => ULift.up (F.map (f.e c z) w)) fun a z => by
    rw [f.nat, F.map_comp]; rfl
theorem Fam.j_gen (f : Fam π h D) (w : F.obj D) (c : C) (z : h.obj c) :
    (f.j F w).app c (gen z) = ULift.up (F.map (f.e c z) w) := ofFam_gen _ _ _ _
theorem Fam.j_smul (f : Fam π h D) (r : R) (w : F.obj D) : f.j F (r • w) = f.j F w ≫ sc _ r :=
  freeAbelianFunctor_hom_ext₂ fun c z => by
    change _ = (sc _ r).app c ((f.j F w).app c (gen z))
    rw [Fam.j_gen, Fam.j_gen, map_smul]; rfl
theorem Fam.j_add (f : Fam π h D) (v w : F.obj D) : f.j F (v + w) = f.j F v + f.j F w :=
  freeAbelianFunctor_hom_ext₂ fun c z => by
    change _ = (f.j F v).app c (gen z) + (f.j F w).app c (gen z)
    rw [Fam.j_gen, Fam.j_gen, Fam.j_gen, map_add]; rfl
theorem Fam.j_zero (f : Fam π h D) : f.j F 0 = 0 := by simpa using f.j_add F 0 0
def Fam.InjectiveUpTo (f : Fam π h D) (S : Set R) : Prop := ∀ s ∈ S, ∀ w, f.j F w = 0 → s • w = 0
def Fam.SurjectiveUpTo (f : Fam π h D) (S : Set R) : Prop := ∀ s ∈ S, ∀ φ, ∃ w, f.j F w = φ ≫ sc _ s
variable {F} {S : Set R}
theorem Fam.injectiveUpTo_of_smul_eq_zero (f : Fam π h D) {c : C} (z : h.obj c)
    (H : ∀ s ∈ S, ∀ w, F.map (f.e c z) w = 0 → s • w = 0) : f.InjectiveUpTo F S := fun s hs w e =>
  H s hs w (by have := f.j_gen F w c z; rw [e] at this; exact (congrArg ULift.down this).symm)
theorem Fam.surjectiveUpTo_of_universal (f : Fam π h D) {c : C} {z : h.obj c} (U : Univ z)
    (H : ∀ s ∈ S, ∀ v, ∃ w, F.map (f.e c z) w = s • v) : f.SurjectiveUpTo F S := fun s hs φ => by
  obtain ⟨w, e⟩ := H s hs (φ.app c (gen z)).down
  exact ⟨w, U.ext (by rw [Fam.j_gen, e]; rfl)⟩
def Fam.rel (f : Fam π h D) (u : B ⟶ Y) (b : B ⟶ D) : Rel h (π ⋙ hc Y) where
  r c z y := u ≫ (show Y ⟶ π.obj c from y) = b ≫ f.e c z
  hr a z y e := by rw [f.nat, ← Category.assoc, ← e, Category.assoc]; rfl
variable (f : Fam π h D) {u : B ⟶ Y} {b : B ⟶ D} (X : Rep u b) (hT : ∀ c, (π.obj c).IsTiltParameterTorsionFree)
def Rep.en (n : ℕ) (c : C) (q : ((f.rel u b).N n).obj c) : X.A n ⟶ π.obj c :=
  (X.univ n _ (hT c) (f.e c q.1.1) q.1.2 q.2).choose
theorem Rep.x_comp_en (n : ℕ) (c : C) (q) : X.x n ≫ X.en f hT n c q = f.e c q.1.1 :=
  (X.univ n _ (hT c) (f.e c q.1.1) q.1.2 q.2).choose_spec.1.1
theorem Rep.vertex_comp_nerveMap (n : ℕ) (c : C) (q) (i) : X.y n i ≫ X.en f hT n c q = q.1.2 i :=
  (X.univ n _ (hT c) (f.e c q.1.1) q.1.2 q.2).choose_spec.1.2 i
theorem Rep.lift_eq_of_comp_eq (n : ℕ) (c : C) (q) (a : X.A n ⟶ π.obj c) (h1 : X.x n ≫ a = f.e c q.1.1)
    (h2 : ∀ i, X.y n i ≫ a = q.1.2 i) : X.en f hT n c q = a :=
  ((X.univ n _ (hT c) (f.e c q.1.1) q.1.2 q.2).choose_spec.2 a ⟨h1, h2⟩).symm
def Rep.fam (n : ℕ) : Fam π ((f.rel u b).N n) (X.A n) where
  e := X.en f hT n
  nat a q := X.lift_eq_of_comp_eq f hT n _ _ _ (by rw [← Category.assoc, X.x_comp_en]; exact (f.nat _ _).symm)
    fun i => by rw [← Category.assoc, X.vertex_comp_nerveMap]; rfl
theorem Rep.en_res_succAbove (n : ℕ) (c : C) (q) (i : Fin (n + 1)) :
    X.en f hT n c (((f.rel u b).res i.succAbove).app c q) = X.δ n i ≫ X.en f hT (n + 1) c q :=
  X.lift_eq_of_comp_eq f hT n _ _ _ (by rw [← Category.assoc, X.hx, X.x_comp_en]; rfl)
    fun j => by rw [← Category.assoc, X.hy, X.vertex_comp_nerveMap]; rfl
theorem Rep.j_d (n : ℕ) (w : F.obj (X.A n)) :
    (X.fam f hT (n + 1)).j F (X.d F n w) = (f.rel u b).d n ≫ (X.fam f hT n).j F w :=
  freeAbelianFunctor_hom_ext₂ fun c q => by
    change _ = ((X.fam f hT n).j F w).app c (((f.rel u b).d n).app c (gen q))
    rw [Rel.d_gen, map_sum, Fam.j_gen, Cos.d_apply, map_sum]
    refine (map_sum (AddEquiv.ulift (α := F.obj (π.obj c))).symm _ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, map_zsmul, map_zsmul, Fam.j_gen]
    change _ = _ • ULift.up (F.map (X.en f hT n c _) w)
    rw [X.en_res_succAbove, F.map_comp]; rfl
theorem Rep.hex (hS : EveryElementIsProduct S) (I : ∀ n, (X.fam f hT n).InjectiveUpTo F S) (J : ∀ n, (X.fam f hT n).SurjectiveUpTo F S)
    (H : X.CosimplicialExactUpTo F S) : (f.rel u b).rs.HomExactUpTo (sc (π ⋙ F) '' S) := by
  have key : ∀ n a, a ∈ S → ∀ b' ∈ S, ∀ φ : FreeAbelianFunctor.obj ((f.rel u b).N n) ⟶ _, (f.rel u b).d n ≫ φ = 0 →
      ∃ w, (X.fam f hT n).j F w = φ ≫ sc _ (a * b') ∧ X.d F n w = 0 := fun n a ha b' hb φ e => by
    obtain ⟨w, hw⟩ := J n a ha φ
    refine ⟨b' • w, by rw [Fam.j_smul, hw, sc_mul, Category.assoc], ?_⟩
    rw [map_smul]
    exact I _ _ hb _ (by rw [X.j_d, hw, ← Category.assoc, e, zero_comp])
  constructor
  · rintro _ ⟨s, hs, rfl⟩ φ e
    obtain ⟨a, ha, b', hb, c, hc, rfl⟩ := hS.three hs
    obtain ⟨w, h1, h2⟩ := key 0 a ha b' hb φ e
    rw [sc_mul, ← Category.assoc, ← h1, ← Fam.j_smul, H.h0 c hc w h2, Fam.j_zero]
  · rintro n _ ⟨s, hs, rfl⟩ φ e
    obtain ⟨a, ha, b', hb, c, hc, rfl⟩ := hS.three hs
    obtain ⟨w, h1, h2⟩ := key (n + 1) a ha b' hb φ e
    obtain ⟨v, hv⟩ := H.h1 n c hc w h2
    refine ⟨(X.fam f hT n).j F v, ?_⟩
    rw [sc_mul, ← Category.assoc, ← h1, ← Fam.j_smul, ← hv, X.j_d]; rfl
theorem Rep.ex (hS : EveryElementIsProduct S) (I : ∀ n, (X.fam f hT n).InjectiveUpTo F S) (J : ∀ n, (X.fam f hT n).SurjectiveUpTo F S)
    (H : (f.rel u b).rs.HomExactUpTo (sc (π ⋙ F) '' S)) : X.CosimplicialExactUpTo F S := by
  constructor
  · intro s hs z e
    obtain ⟨a, ha, b', hb, rfl⟩ := hS s hs
    rw [mul_smul]
    refine I 0 a ha _ ?_
    rw [Fam.j_smul]
    exact H.h0 _ ⟨_, hb, rfl⟩ _ ((X.j_d f hT 0 z).symm.trans (by rw [e, Fam.j_zero]))
  · intro n s hs z e
    obtain ⟨a, ha, b', hb, c, hc, rfl⟩ := hS.three hs
    obtain ⟨ψ, h1⟩ := H.h1 n _ ⟨_, ha, rfl⟩ ((X.fam f hT (n + 1)).j F z)
      ((X.j_d f hT _ z).symm.trans (by rw [e, Fam.j_zero]))
    obtain ⟨w, hw⟩ := J n b' hb ψ
    refine ⟨c • w, ?_⟩
    rw [map_smul, mul_comm _ c, mul_smul, ← sub_eq_zero, ← smul_sub]
    refine I _ c hc _ ?_
    have := (X.fam f hT (n + 1)).j_add F (X.d F n w - (a * b') • z) ((a * b') • z)
    rw [sub_add_cancel, X.j_d, hw, Fam.j_smul, sc_mul, ← Category.assoc _ _ (sc _ b'),
      ← Category.assoc _ _ (sc _ b'), h1] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
end
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime]
@[instance_reducible] def alg (C : Pf p) : Algebra (Fl p) C.T := C.s.toAlgebra
attribute [local instance] alg
def ah {B C : Pf p} (f : B ⟶ C) : B.T →ₐ[Fl p] C.T := ⟨f.f, fun r => RingHom.congr_fun f.hs r⟩
theorem tIm {B C : Pf p} (f : B ⟶ C) : ∀ x ∈ B.tI, f.f x ∈ C.tI := by
  intro x hx
  rw [B.htI, Ideal.mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [C.htI, map_mul, ← RingHom.comp_apply, f.hs]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
abbrev tS (C : Pf p) : Submodule (Fl p) C.T := C.tI.restrictScalars (Fl p)
variable (p) in
def F0 : Pf p ⥤ ModuleCat.{0} (Fl p) where
  obj C := ModuleCat.of (Fl p) (C.T ⧸ tS C)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (ah f).toLinearMap fun x hx => tIm f x hx)
  map_id C := by ext x; rfl
  map_comp f g := by ext x; rfl
def mk {C : Pf p} (b : C.T) : (F0 p).obj C := Submodule.Quotient.mk (p := tS C) b
theorem mk_surj {C : Pf p} (z : (F0 p).obj C) : ∃ b, mk b = z := Submodule.Quotient.mk_surjective _ z
theorem F0_mk {B C : Pf p} (f : B ⟶ C) (b : B.T) : (F0 p).map f (mk b) = mk (f.f b) := rfl
theorem smul_mk {C : Pf p} (x : Fl p) (b : C.T) : x • (mk b : (F0 p).obj C) = mk (C.s x * b) := rfl
theorem mk_eq_zero {C : Pf p} {b : C.T} : (mk b : (F0 p).obj C) = 0 ↔ b ∈ C.tI :=
  Submodule.Quotient.mk_eq_zero _
theorem mk_add {C : Pf p} (a b : C.T) : (mk (a + b) : (F0 p).obj C) = mk a + mk b := rfl
theorem mk_sub {C : Pf p} (a b : C.T) : (mk (a - b) : (F0 p).obj C) = mk a - mk b := rfl
variable (p) in
def S0 : Set (Fl p) := {x | nF x < 1}
theorem sp0 : EveryElementIsProduct (S0 p) := fun s hs => by
  obtain ⟨a, b, ha, hb, rfl⟩ := D.split hs
  exact ⟨a, ha, b, hb, rfl⟩
structure TorsionFreeUnder (B : Pf p) : Type 1 where
  E : Pf p
  tf : E.IsTiltParameterTorsionFree
  β : B ⟶ E
instance (B : Pf p) : Category.{0} (TorsionFreeUnder B) where
  Hom c c' := {a : c.E ⟶ c'.E // c.β ≫ a = c'.β}
  id c := ⟨𝟙 _, Category.comp_id _⟩
  comp a b := ⟨a.1 ≫ b.1, by rw [← Category.assoc, a.2, b.2]⟩
  id_comp a := Subtype.ext (Category.id_comp _)
  comp_id a := Subtype.ext (Category.comp_id _)
  assoc a b c := Subtype.ext (Category.assoc _ _ _)
variable {B Y D : Pf p}
variable (B) in
def TorsionFreeUnder.π : TorsionFreeUnder B ⥤ Pf p where
  obj c := c.E
  map a := a.1
def hD (b : B ⟶ D) : TorsionFreeUnder B ⥤ Type where
  obj c := {z : D ⟶ c.E // b ≫ z = c.β}
  map a := TypeCat.ofHom fun z => ⟨z.1 ≫ a.1, by rw [← Category.assoc, z.2, a.2]⟩
  map_id c := by ext z; exact Category.comp_id _
  map_comp a a' := by ext z; exact (Category.assoc _ _ _).symm
def fD (b : B ⟶ D) : Fam (TorsionFreeUnder.π B) (hD b) D where
  e c z := z.1
  nat a z := rfl
def ReceivesMapFrom (u : B ⟶ Y) (c : TorsionFreeUnder B) : Prop := ∃ y : Y ⟶ c.E, u ≫ y = c.β
def P (u : B ⟶ Y) : Prop := Cov (sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p) (ReceivesMapFrom u)
variable {u : B ⟶ Y} {b : B ⟶ D}
theorem hT (c : TorsionFreeUnder B) : ((TorsionFreeUnder.π B).obj c).IsTiltParameterTorsionFree := c.tf
theorem exists_universal_nerve_element (X : Rep u b) (n : ℕ) : ∃ (c : TorsionFreeUnder B) (q : (((fD b).rel u b).N n).obj c),
    Univ q ∧ (∀ s ∈ S0 p, ∀ w, (F0 p).map (X.en (fD b) hT n c q) w = 0 → s • w = 0) ∧
    ∀ v, ∃ w, (F0 p).map (X.en (fD b) hT n c q) w = v := by
  obtain ⟨A', r, tf, -, -, ai, rat⟩ := PerfectRingCohomology.D.bar p (X.A n)
  let c0 : TorsionFreeUnder B := ⟨A', tf, b ≫ X.x n ≫ r⟩
  let q0 : (((fD b).rel u b).N n).obj c0 := ⟨(⟨X.x n ≫ r, rfl⟩, fun i => X.y n i ≫ r), fun i => by
    change u ≫ X.y n i ≫ r = b ≫ X.x n ≫ r
    rw [← Category.assoc, X.w, Category.assoc]⟩
  have hr : X.en (fD b) hT n c0 q0 = r := X.lift_eq_of_comp_eq _ _ _ _ _ _ rfl fun _ => rfl
  refine ⟨c0, q0, fun c q => ?_, fun s hs w e => ?_, fun v => ?_⟩
  · obtain ⟨α, ⟨h1, h2⟩, hα⟩ := X.univ n c.E c.tf q.1.1.1 q.1.2 q.2
    obtain ⟨ā, hā, hu⟩ := rat.univ c.E c.tf α (by simp)
    have hβ : c0.β ≫ ā = c.β := by
      change (b ≫ X.x n ≫ r) ≫ ā = c.β
      simp only [Category.assoc, hā, h1]; exact q.1.1.2
    refine ⟨⟨ā, hβ⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun i => ?_)), fun a' e => ?_⟩
    · change (X.x n ≫ r) ≫ ā = _; rw [Category.assoc, hā, h1]
    · change (X.y n i ≫ r) ≫ ā = _; rw [Category.assoc, hā, h2]
    · refine Subtype.ext (hu a'.1 ?_)
      refine hα _ ⟨?_, fun i => ?_⟩
      · exact (Category.assoc _ _ _).symm.trans (congrArg (fun q => q.1.1.1) e)
      · exact (Category.assoc _ _ _).symm.trans (congrArg (fun q => q.1.2 i) e)
  · obtain ⟨w, rfl⟩ := mk_surj w
    rw [hr, F0_mk, mk_eq_zero] at e
    rw [smul_mk, mk_eq_zero]; exact ai.inj s hs w e
  · obtain ⟨v, rfl⟩ := mk_surj v
    obtain ⟨w, hw⟩ := ai.surj v
    exact ⟨mk w, by rw [hr, F0_mk, eq_comm, ← sub_eq_zero, ← mk_sub, mk_eq_zero]; exact hw⟩
theorem ji (X : Rep u b) (n : ℕ) : (X.fam (fD b) hT n).InjectiveUpTo (F0 p) (S0 p) := by
  obtain ⟨c, q, -, h, -⟩ := exists_universal_nerve_element X n
  exact Fam.injectiveUpTo_of_smul_eq_zero _ q h
theorem js (X : Rep u b) (n : ℕ) : (X.fam (fD b) hT n).SurjectiveUpTo (F0 p) (S0 p) := by
  obtain ⟨c, q, U, -, h⟩ := exists_universal_nerve_element X n
  refine Fam.surjectiveUpTo_of_universal _ U fun s _ v => ?_
  obtain ⟨w, hw⟩ := h (s • v)
  exact ⟨w, hw⟩
theorem projective_freeAbelian_nerve (X : Rep u b) (n : ℕ) : Projective (FreeAbelianFunctor.obj (((fD b).rel u b).N n)) := by
  obtain ⟨c, q, U, -⟩ := exists_universal_nerve_element X n
  exact U.proj
theorem surjective_face_of_receivesMapFrom (c : TorsionFreeUnder B) (h : ReceivesMapFrom u c) : Surjective ((((fD b).rel u b).d 0).app c) :=
  Rel.surj _ c fun z => by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy.trans z.2.symm⟩
theorem P.ex (X : Rep u b) (hP : P u) : X.CosimplicialExactUpTo (F0 p) (S0 p) := by
  have : ∀ n, Projective (((fD b).rel u b).rs.P n) := projective_freeAbelian_nerve X
  refine X.ex (fD b) hT sp0 (ji X) (js X) (ExactChainComplex.hex (sp0.spl _) fun q => hP q _ ?_)
  exact Van.coker _ fun c h => surjective_face_of_receivesMapFrom c h
theorem P.k (X : Rep u b) (hX : X.CosimplicialExactUpTo (F0 p) (S0 p)) (q : ℕ) :
    K.{2} (sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p) (cokernel (((fD b).rel u b).d 0)) q := by
  have : ∀ n, Projective (((fD b).rel u b).rs.P n) := projective_freeAbelian_nerve X
  exact ExactChainComplex.k_all (R := ((fD b).rel u b).rs) (sp0.spl _) (X.hex (fD b) hT sp0 (ji X) (js X) hX) q
theorem univ_id (c : TorsionFreeUnder B) : Univ (h := hD c.β) (c := c) ⟨𝟙 _, Category.comp_id _⟩ := fun c' y =>
  ⟨⟨y.1, y.2⟩, Subtype.ext (Category.id_comp _), fun a e =>
    Subtype.ext ((Category.id_comp _).symm.trans (congrArg Subtype.val e))⟩
theorem universal_torsionFreeUnder (c : TorsionFreeUnder B) : Univ (h := ((fD c.β).rel u c.β).N 0) (c := c)
    ⟨(⟨𝟙 _, Category.comp_id _⟩, Fin.elim0), fun i => i.elim0⟩ := fun c' y =>
  ⟨⟨y.1.1.1, y.1.1.2⟩, Subtype.ext (Prod.ext (Subtype.ext (Category.id_comp _))
    (funext fun i => i.elim0)), fun a e => Subtype.ext ((Category.id_comp _).symm.trans
      (congrArg (fun q => q.1.1.1) e))⟩
theorem P.of (h : ∀ c : TorsionFreeUnder B, ∃ X : Rep u c.β, X.CosimplicialExactUpTo (F0 p) (S0 p)) : P u := by
  refine Cov.trans' (sp0.spl _) cov_top fun c _ => ?_
  obtain ⟨X, hX⟩ := h c
  refine ⟨((fD c.β).rel u c.β).N 0, _, FreeAbelianFunctor.obj (((fD c.β).rel u c.β).N 1),
    ((fD c.β).rel u c.β).d 0, universal_torsionFreeUnder c, fun c' h => surjective_face_of_receivesMapFrom c' h, P.k X hX, fun N hN φ => ?_⟩
  refine Van.hom (fun c' q => ?_) hN φ
  exact ⟨q.1.2 0, (q.2 0).trans q.1.1.2⟩
end
end PerfectRingCohomology.E
end
section

open CategoryTheory Limits Function
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B Y D : Pf p} (u : B ⟶ Y) (b : B ⟶ D)
structure CosimplicialLevel (n : ℕ) where
  A : Pf p
  x : D ⟶ A
  y : Fin n → (Y ⟶ A)
  w : ∀ i, u ≫ y i = b ≫ x
def lv : (n : ℕ) → CosimplicialLevel u b n
  | 0 => ⟨D, 𝟙 _, Fin.elim0, fun i => i.elim0⟩
  | n + 1 =>
    let L := lv n
    ⟨pushout (b ≫ L.x) u, L.x ≫ pushout.inl _ _, Fin.cons (pushout.inr _ _) fun j => L.y j ≫ pushout.inl _ _,
      fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using (pushout.condition (f := b ≫ L.x) (g := u)).symm
        · simp only [Fin.cons_succ]; rw [← Category.assoc, L.w, Category.assoc]⟩
theorem lv_universal_property : ∀ (n : ℕ) (E : Pf p) (x' : D ⟶ E) (y' : Fin n → (Y ⟶ E)), (∀ i, u ≫ y' i = b ≫ x') →
    ∃! a : (lv u b n).A ⟶ E, (lv u b n).x ≫ a = x' ∧ ∀ i, (lv u b n).y i ≫ a = y' i
  | 0, E, x', y', _ => ⟨x', ⟨Category.id_comp _, fun i => i.elim0⟩, fun a h => (Category.id_comp _).symm.trans h.1⟩
  | n + 1, E, x', y', h => by
    obtain ⟨a, ⟨h1, h2⟩, hu⟩ := lv_universal_property n E x' (fun j => y' j.succ) fun j => h _
    refine ⟨pushout.desc a (y' 0) (by rw [Category.assoc, h1, h 0]), ⟨?_, fun i => ?_⟩, fun a' e => ?_⟩
    · change ((lv u b n).x ≫ pushout.inl _ _) ≫ _ = _; simp [h1]
    · refine Fin.cases ?_ (fun j => ?_) i
      · change Fin.cons (α := fun _ => Y ⟶ pushout (b ≫ (lv u b n).x) u) _ _ 0 ≫ _ = _; simp
      · change Fin.cons (α := fun _ => Y ⟶ pushout (b ≫ (lv u b n).x) u) _ _ j.succ ≫ _ = _
        simp [h2]
    · refine pushout.hom_ext ?_ ?_
      · rw [pushout.inl_desc]
        refine hu _ ⟨?_, fun j => ?_⟩
        · have := e.1; change ((lv u b n).x ≫ pushout.inl _ _) ≫ _ = _ at this; simpa using this
        · have := e.2 j.succ
          change Fin.cons (α := fun _ => Y ⟶ pushout (b ≫ (lv u b n).x) u) _ _ j.succ ≫ _ = _ at this
          simpa using this
      · rw [pushout.inr_desc]
        have := e.2 0
        change Fin.cons (α := fun _ => Y ⟶ pushout (b ≫ (lv u b n).x) u) _ _ 0 ≫ _ = _ at this
        simpa using this
theorem nerveLevel_hom_ext {n : ℕ} {E : Pf p} {a a' : (lv u b n).A ⟶ E} (h1 : (lv u b n).x ≫ a = (lv u b n).x ≫ a')
    (h2 : ∀ i, (lv u b n).y i ≫ a = (lv u b n).y i ≫ a') : a = a' := by
  obtain ⟨c, -, hc⟩ := lv_universal_property u b n E _ (fun i => (lv u b n).y i ≫ a') fun i => by
    rw [← Category.assoc, (lv u b n).w, Category.assoc]
  exact (hc a ⟨h1, h2⟩).trans (hc a' ⟨rfl, fun _ => rfl⟩).symm
def lvδ (n : ℕ) (i : Fin (n + 1)) : (lv u b n).A ⟶ (lv u b (n + 1)).A :=
  (lv_universal_property u b n _ (lv u b (n + 1)).x (fun j => (lv u b (n + 1)).y (i.succAbove j))
    fun j => (lv u b (n + 1)).w _).choose
def hrep : Rep u b where
  A n := (lv u b n).A
  δ := lvδ u b
  x n := (lv u b n).x
  y n := (lv u b n).y
  w n := (lv u b n).w
  univ n E _ x' y' h := lv_universal_property u b n E x' y' h
  hx n i := (lv_universal_property u b n _ _ _ fun j => (lv u b (n + 1)).w _).choose_spec.1.1
  hy n i j := (lv_universal_property u b n _ _ _ fun j => (lv u b (n + 1)).w _).choose_spec.1.2 j
theorem nerveRep_hom_ext {n : ℕ} {E : Pf p} {a a' : (hrep u b).A n ⟶ E}
    (h1 : (hrep u b).x n ≫ a = (hrep u b).x n ≫ a')
    (h2 : ∀ i, (hrep u b).y n i ≫ a = (hrep u b).y n i ≫ a') : a = a' := nerveLevel_hom_ext u b h1 h2
theorem nerveRep_coface_zero (n : ℕ) : (hrep u b).δ n 0 = pushout.inl (b ≫ (lv u b n).x) u :=
  nerveRep_hom_ext u b ((hrep u b).hx n 0) fun j => by
    rw [(hrep u b).hy]; simp only [Fin.succAbove_zero]; rfl
theorem nerveRep_vertex_zero (n : ℕ) : (hrep u b).y (n + 1) 0 = pushout.inr (b ≫ (lv u b n).x) u := rfl
theorem hrep_isPushout (n : ℕ) : IsPushout u (b ≫ (hrep u b).x n) ((hrep u b).y (n + 1) 0) ((hrep u b).δ n 0) := by
  rw [nerveRep_coface_zero, nerveRep_vertex_zero]; exact (IsPushout.of_hasPushout _ _).flip
theorem nerveRep_coface_comp_coface (n : ℕ) (i : Fin (n + 1)) :
    (hrep u b).δ n 0 ≫ (hrep u b).δ (n + 1) i.succ = (hrep u b).δ n i ≫ (hrep u b).δ (n + 1) 0 :=
  nerveRep_hom_ext u b (by simp only [← Category.assoc, Rep.hx])
    fun j => by simp only [← Category.assoc, Rep.hy, Fin.succAbove_zero,
      Fin.succ_succAbove_succ]
theorem nerveRep_vertex_comp_coface (n : ℕ) (i : Fin (n + 1)) :
    (hrep u b).y (n + 1) 0 ≫ (hrep u b).δ (n + 1) i.succ = (hrep u b).y (n + 2) 0 := by
  rw [Rep.hy, Fin.succ_succAbove_zero]

variable {A B' Y' : Pf p} {k : A ⟶ B} {w : A ⟶ Y} {g : B ⟶ Y'} {j : Y ⟶ Y'}
def Rep.down (sq : IsPushout k w g j) (X : Rep g b) : Rep w (k ≫ b) where
  toCos := X.toCos
  x := X.x
  y n i := j ≫ X.y n i
  w n i := by rw [← Category.assoc, ← sq.w, Category.assoc, X.w, Category.assoc]
  univ n E hE x' y' h := by
    have e : ∀ i, w ≫ y' i = k ≫ b ≫ x' := fun i => by rw [h i, Category.assoc]
    obtain ⟨a, ⟨h1, h2⟩, hu⟩ := X.univ n E hE x' (fun i => sq.desc (b ≫ x') (y' i) (e i).symm)
      fun i => sq.inl_desc _ _ _
    refine ⟨a, ⟨h1, fun i => by rw [Category.assoc, h2, sq.inr_desc]⟩, fun a' e' => hu a' ⟨e'.1,
      fun i => sq.hom_ext ?_ ?_⟩⟩
    · rw [sq.inl_desc, ← Category.assoc, X.w, Category.assoc, e'.1]
    · rw [sq.inr_desc, ← Category.assoc, e'.2 i]
  hx := X.hx
  hy n i m := by rw [Category.assoc, X.hy]
def Rep.up (sq : IsPushout k w g j) (X : Rep w (k ≫ b)) : Rep g b where
  toCos := X.toCos
  x := X.x
  y n i := sq.desc (b ≫ X.x n) (X.y n i) (by rw [X.w, Category.assoc])
  w n i := sq.inl_desc _ _ _
  univ n E hE x' y' h := by
    obtain ⟨a, ⟨h1, h2⟩, hu⟩ := X.univ n E hE x' (fun i => j ≫ y' i) fun i => by
      rw [← Category.assoc, ← sq.w, Category.assoc, h i, Category.assoc]
    refine ⟨a, ⟨h1, fun i => sq.hom_ext ?_ ?_⟩, fun a' e' => hu a' ⟨e'.1, fun i => ?_⟩⟩
    · rw [← Category.assoc, sq.inl_desc, Category.assoc, h1, h i]
    · rw [← Category.assoc, sq.inr_desc, h2]
    · rw [← e'.2 i, ← Category.assoc, sq.inr_desc]
  hx := X.hx
  hy n i m := sq.hom_ext (by rw [← Category.assoc, sq.inl_desc, sq.inl_desc, Category.assoc, X.hx])
    (by rw [← Category.assoc, sq.inr_desc, sq.inr_desc, X.hy])
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {A B C Y D : Pf p}
theorem P.mono {u : B ⟶ Y} {u' : B ⟶ C} (h : P u) (e : ∀ c, ReceivesMapFrom u c → ReceivesMapFrom u' c) : P u' := Cov.mono h e
theorem P.loc {u : B ⟶ Y} {W : TorsionFreeUnder B → Prop} (hW : Cov (sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p) W)
    (h : ∀ c : TorsionFreeUnder B, W c → ∃ X : Rep u c.β, X.CosimplicialExactUpTo (F0 p) (S0 p)) : P u := by
  refine Cov.trans' (sp0.spl _) hW fun c hc => ?_
  obtain ⟨X, hX⟩ := h c hc
  refine ⟨((fD c.β).rel u c.β).N 0, _, FreeAbelianFunctor.obj (((fD c.β).rel u c.β).N 1),
    ((fD c.β).rel u c.β).d 0, universal_torsionFreeUnder c, fun c' h => surjective_face_of_receivesMapFrom c' h, P.k X hX, fun N hN φ => ?_⟩
  refine Van.hom (fun c' q => ?_) hN φ
  exact ⟨q.1.2 0, (q.2 0).trans q.1.1.2⟩
theorem P.iff {u : B ⟶ Y} : P u ↔ ∀ (D : Pf p) (b : B ⟶ D), (hrep u b).CosimplicialExactUpTo (F0 p) (S0 p) :=
  ⟨fun h _ b => P.ex (hrep u b) h, fun h => P.of fun c => ⟨hrep u c.β, h _ _⟩⟩
theorem P.push {u : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D} {v : C ⟶ D} (sq : IsPushout u f g v)
    (h : P u) : P v :=
  P.of fun c => ⟨Rep.up (b := c.β) sq.flip (hrep u (f ≫ c.β)), P.ex (hrep u (f ≫ c.β)) h⟩
theorem P.comp {u : A ⟶ B} {v : B ⟶ C} (hu : P u) (hv : P v) : P (u ≫ v) := by
  have sq := IsPushout.of_hasPushout u (u ≫ v)
  have hg : P (pushout.inl u (u ≫ v)) := hv.mono fun c ⟨z, hz⟩ =>
    ⟨pushout.desc c.β z (by rw [Category.assoc, hz]), pushout.inl_desc _ _ _⟩
  refine P.loc hu fun c ⟨y, hy⟩ => ?_
  rw [← hy]
  exact ⟨Rep.down y sq (hrep _ y), P.ex (hrep _ y) hg⟩
def alternatingCofaceSum (X : Cos p) (n : ℕ) (w : (X.A n).T) : (X.A (n + 1)).T :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (X.δ n i).f w
theorem d_mk (X : Cos p) (n : ℕ) (w : (X.A n).T) : X.d (F0 p) n (mk w) = mk (alternatingCofaceSum X n w) := by
  rw [Cos.d_apply, alternatingCofaceSum, show ∀ z : (X.A (n + 1)).T, (mk z : (F0 p).obj _) = (tS _).mkQ z from fun _ => rfl,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]; rfl
theorem cosimplicialDifferential_add (X : Cos p) (n : ℕ) (v w : (X.A n).T) : alternatingCofaceSum X n (v + w) = alternatingCofaceSum X n v + alternatingCofaceSum X n w := by
  simp [alternatingCofaceSum, Finset.sum_add_distrib]
theorem cosimplicialDifferential_zero (X : Cos p) (n : ℕ) : alternatingCofaceSum X n 0 = 0 := by simp [alternatingCofaceSum]
theorem dR_map_neg (X : Cos p) (n : ℕ) (v : (X.A n).T) : alternatingCofaceSum X n (-v) = -alternatingCofaceSum X n v := by simp [alternatingCofaceSum]
def imR (X : Cos p) (n : ℕ) : AddSubgroup (X.A (n + 1)).T where
  carrier := {v | ∃ w, alternatingCofaceSum X n w = v}
  add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v + w, cosimplicialDifferential_add X n v w⟩
  zero_mem' := ⟨0, cosimplicialDifferential_zero X n⟩
  neg_mem' := by rintro _ ⟨v, rfl⟩; exact ⟨-v, dR_map_neg X n v⟩
theorem P.of_pure {u : B ⟶ Y} (hu : Pf.Pure u) : P u := by
  refine P.iff.2 fun D b => ⟨fun s hs z e => ?_, fun n s hs z e => ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surj z
    rw [d_mk, mk_eq_zero, alternatingCofaceSum, Fin.sum_univ_one] at e
    obtain ⟨m, hm, h⟩ := hu _ _ _ (hrep_isPushout u b 0) ⊥ (fun b' m h => by
        rw [AddSubgroup.mem_bot] at h ⊢; rw [h, mul_zero]) a 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (by simpa using e) s hs
    rw [(AddSubgroup.mem_bot).1 hm, sub_zero] at h
    rw [smul_mk, mk_eq_zero]; exact h
  · obtain ⟨a, rfl⟩ := mk_surj z
    rw [d_mk, mk_eq_zero] at e
    obtain ⟨k, ys, as, ha⟩ := Pf.psum (hrep_isPushout u b n) a
    have hN : ∀ (b' : B.T) m, m ∈ imR (hrep u b).toCos n → (b ≫ (hrep u b).x (n + 1)).f b' * m ∈ imR (hrep u b).toCos n := by
      rintro b' _ ⟨w, rfl⟩
      refine ⟨(b ≫ (hrep u b).x n).f b' * w, ?_⟩
      simp only [alternatingCofaceSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← Pf.comp_f, Category.assoc, (hrep u b).hx, mul_smul_comm]
    have hi : ∀ i' : Fin (n + 1), ((hrep u b).δ (n + 1) i'.succ).f a = ∑ k', ((hrep u b).y (n + 2) 0).f (ys k') *
        ((hrep u b).δ (n + 1) 0).f (((hrep u b).δ n i').f (as k')) := by
      intro i'; rw [ha, map_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul, ← Pf.comp_f, ← Pf.comp_f, nerveRep_vertex_comp_coface, ← Pf.comp_f, nerveRep_coface_comp_coface, Pf.comp_f]
    have key : alternatingCofaceSum (hrep u b).toCos (n + 1) a = ((hrep u b).δ (n + 1) 0).f a - ∑ k', ((hrep u b).y (n + 2) 0).f (ys k') *
        ((hrep u b).δ (n + 1) 0).f (alternatingCofaceSum (hrep u b).toCos n (as k')) := by
      rw [alternatingCofaceSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg]
      congr 1
      simp only [alternatingCofaceSum, map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hi, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.smul_sum]
    obtain ⟨m, ⟨w, rfl⟩, h⟩ := hu _ _ _ (hrep_isPushout u b (n + 1)) (imR (hrep u b).toCos n) hN a k ys
      (fun i => alternatingCofaceSum (hrep u b).toCos n (as i)) (fun i => ⟨_, rfl⟩) (by rw [← key]; exact e) s hs
    exact ⟨mk w, by rw [d_mk, smul_mk, eq_comm, ← sub_eq_zero, ← mk_sub, mk_eq_zero]; exact h⟩
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B Y E0 : Pf p}
def hdesc (u : B ⟶ Y) (b : B ⟶ E0) (n : ℕ) {E : Pf p} (x' : E0 ⟶ E) (y' : Fin n → (Y ⟶ E))
    (h : ∀ i, u ≫ y' i = b ≫ x') : (hrep u b).A n ⟶ E := (lv_universal_property u b n E x' y' h).exists.choose
theorem amitsur_x_comp_desc (u : B ⟶ Y) (b : B ⟶ E0) (n : ℕ) {E : Pf p} (x' : E0 ⟶ E) (y' : Fin n → (Y ⟶ E)) (h) :
    (hrep u b).x n ≫ hdesc u b n x' y' h = x' := (lv_universal_property u b n E x' y' h).exists.choose_spec.1
theorem amitsur_y_comp_desc (u : B ⟶ Y) (b : B ⟶ E0) (n : ℕ) {E : Pf p} (x' : E0 ⟶ E) (y' : Fin n → (Y ⟶ E)) (h) (i) :
    (hrep u b).y n i ≫ hdesc u b n x' y' h = y' i := (lv_universal_property u b n E x' y' h).exists.choose_spec.2 i
variable {J : Type} [SmallCategory J] [IsFiltered J] (Dg : J ⥤ Pf p) (c : Cocone Dg) (hc : IsColimit c)
  (u : (Functor.const J).obj B ⟶ Dg) (v : B ⟶ c.pt) (hv : ∀ j, u.app j ≫ c.ι.app j = v) (b : B ⟶ E0)
theorem un {j k : J} (a : j ⟶ k) : u.app j ≫ Dg.map a = u.app k := by
  have := u.naturality a; simpa using this.symm
def tr (n : ℕ) {j k : J} (a : j ⟶ k) : (hrep (u.app j) b).A n ⟶ (hrep (u.app k) b).A n :=
  hdesc _ _ n ((hrep (u.app k) b).x n) (fun i => Dg.map a ≫ (hrep (u.app k) b).y n i) fun i => by
    rw [← Category.assoc, un Dg u a, Rep.w]
theorem tr_y (n : ℕ) {j k : J} (a : j ⟶ k) (i : Fin n) {E : Pf p} (h : (hrep (u.app k) b).A n ⟶ E) :
    (hrep (u.app j) b).y n i ≫ tr Dg u b n a ≫ h = Dg.map a ≫ (hrep (u.app k) b).y n i ≫ h := by
  rw [← Category.assoc, tr, amitsur_y_comp_desc, Category.assoc]
def Φ (n : ℕ) : J ⥤ Pf p where
  obj j := (hrep (u.app j) b).A n
  map a := tr Dg u b n a
  map_id j := nerveRep_hom_ext _ _ (by rw [tr, amitsur_x_comp_desc]; rfl) fun i => by
    rw [tr, amitsur_y_comp_desc, Dg.map_id, Category.id_comp]; rfl
  map_comp a a' := nerveRep_hom_ext _ _ (by simp only [tr, ← Category.assoc, amitsur_x_comp_desc])
    fun i => by
      simp only [tr, Dg.map_comp, Category.assoc]
      conv_rhs => rw [← Category.assoc, amitsur_y_comp_desc, Category.assoc, amitsur_y_comp_desc]
      exact amitsur_y_comp_desc _ _ _ _ _ _ _
include hv in
theorem κh (n : ℕ) (j : J) (i : Fin n) : u.app j ≫ c.ι.app j ≫ (hrep v b).y n i = b ≫ (hrep v b).x n := by
  rw [← Category.assoc, hv, Rep.w]
def κ (n : ℕ) : Cocone (Φ Dg u b n) where
  pt := (hrep v b).A n
  ι := { app j := hdesc (u.app j) b n ((hrep v b).x n) (fun i => c.ι.app j ≫ (hrep v b).y n i)
            (κh Dg c u v hv b n j)
         naturality j k a := nerveRep_hom_ext _ _ (by
            change (hrep _ b).x n ≫ tr Dg u b n a ≫ _ = (hrep _ b).x n ≫ _ ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, tr, amitsur_x_comp_desc, amitsur_x_comp_desc, amitsur_x_comp_desc]) fun i => by
            change (hrep _ b).y n i ≫ tr Dg u b n a ≫ _ = (hrep _ b).y n i ≫ _ ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, tr, amitsur_y_comp_desc, Category.assoc, amitsur_y_comp_desc, amitsur_y_comp_desc,
              ← Category.assoc, c.w] }
theorem κ_x (n : ℕ) (j : J) : (hrep (u.app j) b).x n ≫ (κ Dg c u v hv b n).ι.app j = (hrep v b).x n :=
  amitsur_x_comp_desc _ _ _ _ _ (κh Dg c u v hv b n j)
theorem κ_y (n : ℕ) (j : J) (i) : (hrep (u.app j) b).y n i ≫ (κ Dg c u v hv b n).ι.app j =
    c.ι.app j ≫ (hrep v b).y n i := amitsur_y_comp_desc _ _ _ _ _ (κh Dg c u v hv b n j) i
theorem x_const {n : ℕ} (s : Cocone (Φ Dg u b n)) (j k : J) :
    (hrep (u.app j) b).x n ≫ s.ι.app j = (hrep (u.app k) b).x n ≫ s.ι.app k := by
  have e : ∀ {j k : J} (a : j ⟶ k), (hrep (u.app j) b).x n ≫ s.ι.app j =
      (hrep (u.app k) b).x n ≫ s.ι.app k := fun a => by
    rw [← s.w a]; change _ ≫ tr Dg u b n a ≫ _ = _; rw [← Category.assoc, tr, amitsur_x_comp_desc]
  exact (e (IsFiltered.leftToMax j k)).trans (e (IsFiltered.rightToMax j k)).symm
def yComponentCocone {n : ℕ} (s : Cocone (Φ Dg u b n)) (i : Fin n) : Cocone Dg where
  pt := s.pt
  ι := { app := fun j => (hrep (u.app j) b).y n i ≫ s.ι.app j
         naturality := fun j k a => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
          rw [← s.w a]
          change _ = (hrep _ b).y n i ≫ tr Dg u b n a ≫ s.ι.app k
          exact (tr_y Dg u b n a i _).symm }
def ys {n : ℕ} (s : Cocone (Φ Dg u b n)) (i : Fin n) : c.pt ⟶ s.pt := hc.desc (yComponentCocone Dg u b s i)
theorem cocone_comp_ys {n : ℕ} (s : Cocone (Φ Dg u b n)) (i : Fin n) (j : J) :
    c.ι.app j ≫ ys Dg c hc u b s i = (hrep (u.app j) b).y n i ≫ s.ι.app j := hc.fac _ j
def κc (n : ℕ) : IsColimit (κ Dg c u v hv b n) :=
  have j0 : J := IsFiltered.nonempty.some
  { desc := fun s => hdesc v b n ((hrep (u.app j0) b).x n ≫ s.ι.app j0) (ys Dg c hc u b s) fun i => by
      rw [← hv j0, Category.assoc, cocone_comp_ys, ← Category.assoc, Rep.w, Category.assoc]
    fac := fun s j => nerveRep_hom_ext _ _ (by rw [← Category.assoc, κ_x, amitsur_x_comp_desc, x_const])
      fun i => by rw [← Category.assoc, κ_y, Category.assoc, amitsur_y_comp_desc, cocone_comp_ys]
    uniq := fun s m hm => nerveRep_hom_ext _ _ (by rw [amitsur_x_comp_desc, ← κ_x Dg c u v hv b n j0, Category.assoc, hm])
      fun i => by
        rw [amitsur_y_comp_desc]
        refine hc.hom_ext fun j => ?_
        rw [cocone_comp_ys, ← Category.assoc, ← κ_y Dg c u v hv b n j i, Category.assoc, hm] }
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B E0 : Pf p}
theorem dR_naturality (X X' : Cos p) (n : ℕ) (φ : X.A n ⟶ X'.A n) (ψ : X.A (n + 1) ⟶ X'.A (n + 1))
    (h : ∀ i, X.δ n i ≫ ψ = φ ≫ X'.δ n i) (a : (X.A n).T) : ψ.f (alternatingCofaceSum X n a) = alternatingCofaceSum X' n (φ.f a) := by
  simp only [alternatingCofaceSum, map_sum, map_zsmul, ← Pf.comp_f, h]
variable {J : Type} [SmallCategory J] [IsFiltered J] (Dg : J ⥤ Pf p) (c : Cocone Dg) (hc : IsColimit c)
  (u : (Functor.const J).obj B ⟶ Dg) (v : B ⟶ c.pt) (hv : ∀ j, u.app j ≫ c.ι.app j = v) (b : B ⟶ E0)
theorem tr_y' (n : ℕ) {j k : J} (a : j ⟶ k) (i : Fin n) :
    (hrep (u.app j) b).y n i ≫ hdesc _ _ n ((hrep (u.app k) b).x n) (fun i => Dg.map a ≫ (hrep (u.app k) b).y n i)
      (fun i => by rw [← Category.assoc, un Dg u a, Rep.w]) = Dg.map a ≫ (hrep (u.app k) b).y n i :=
  amitsur_y_comp_desc _ _ _ _ _ _ _
theorem κδ (n : ℕ) (j : J) (i : Fin (n + 1)) : (hrep (u.app j) b).δ n i ≫ (κ Dg c u v hv b (n + 1)).ι.app j =
    (κ Dg c u v hv b n).ι.app j ≫ (hrep v b).δ n i :=
  nerveRep_hom_ext _ _ (by rw [← Category.assoc, Rep.hx, κ_x, ← Category.assoc, κ_x, Rep.hx])
    fun m => by rw [← Category.assoc, Rep.hy, κ_y, ← Category.assoc, κ_y, Category.assoc, Rep.hy]
def κm (n : ℕ) (j : J) : (hrep (u.app j) b).A n ⟶ (hrep v b).A n := (κ Dg c u v hv b n).ι.app j
def trm (n : ℕ) {j k : J} (a : j ⟶ k) : (hrep (u.app j) b).A n ⟶ (hrep (u.app k) b).A n := tr Dg u b n a
theorem κm_tr (n : ℕ) {j k : J} (a : j ⟶ k) : trm Dg u b n a ≫ κm Dg c u v hv b n k = κm Dg c u v hv b n j :=
  (κ Dg c u v hv b n).w a
theorem trm_map_comp (n : ℕ) {j k l : J} (a : j ⟶ k) (a' : k ⟶ l) :
    trm Dg u b n (a ≫ a') = trm Dg u b n a ≫ trm Dg u b n a' := (Φ Dg u b n).map_comp a a'
theorem trδ (n : ℕ) {j k : J} (a : j ⟶ k) (i : Fin (n + 1)) :
    (hrep (u.app j) b).δ n i ≫ trm Dg u b (n + 1) a = trm Dg u b n a ≫ (hrep (u.app k) b).δ n i :=
  nerveRep_hom_ext _ _ (by rw [← Category.assoc, Rep.hx, trm, tr, amitsur_x_comp_desc, trm, tr, ← Category.assoc, amitsur_x_comp_desc, Rep.hx])
    fun m => by
      rw [← Category.assoc, Rep.hy, trm, tr, amitsur_y_comp_desc, trm, tr, ← Category.assoc, amitsur_y_comp_desc, Category.assoc,
        Rep.hy]
include hc in
theorem κ_surj (n : ℕ) (a : ((hrep v b).A n).T) :
    ∃ j, ∃ a1 : ((hrep (u.app j) b).A n).T, (κm Dg c u v hv b n j).f a1 = a :=
  D.filt_surj (κc Dg c hc u v hv b n) a
include hc in
theorem κ_eq (n : ℕ) {j : J} {x y : ((hrep (u.app j) b).A n).T}
    (h : (κm Dg c u v hv b n j).f x = (κm Dg c u v hv b n j).f y) :
    ∃ (k : J) (a : j ⟶ k), (trm Dg u b n a).f x = (trm Dg u b n a).f y :=
  D.filt_eq (κc Dg c hc u v hv b n) h
include hc in
theorem lift (n : ℕ) (a : ((hrep v b).A n).T) (e : alternatingCofaceSum (hrep v b).toCos n a ∈ ((hrep v b).A (n + 1)).tI) :
    ∃ j a', (κm Dg c u v hv b n j).f a' = a ∧
      alternatingCofaceSum (hrep (u.app j) b).toCos n a' ∈ ((hrep (u.app j) b).A (n + 1)).tI := by
  obtain ⟨j, a0, rfl⟩ := κ_surj Dg c hc u v hv b n a
  rw [← dR_naturality _ _ n (κm Dg c u v hv b n j) (κm Dg c u v hv b (n + 1) j) (κδ Dg c u v hv b n j),
    Pf.mem_pFlatIdeal_iff_dvd] at e
  obtain ⟨c0, hc0⟩ := e
  obtain ⟨k, ck, rfl⟩ := κ_surj Dg c hc u v hv b (n + 1) c0
  have : (κm Dg c u v hv b (n + 1) (IsFiltered.max j k)).f
      ((trm Dg u b (n + 1) (IsFiltered.leftToMax j k)).f (alternatingCofaceSum _ n a0)) =
      (κm Dg c u v hv b (n + 1) (IsFiltered.max j k)).f
      (((hrep (u.app (IsFiltered.max j k)) b).A (n + 1)).s (pb p) *
        (trm Dg u b (n + 1) (IsFiltered.rightToMax j k)).f ck) := by
    rw [map_mul, Pf.Hom.s, ← Pf.comp_f, ← Pf.comp_f, κm_tr, κm_tr, hc0]
  obtain ⟨l', γ, hγ⟩ := κ_eq Dg c hc u v hv b (n + 1) this
  refine ⟨l', (trm Dg u b n (IsFiltered.leftToMax j k ≫ γ)).f a0, ?_, ?_⟩
  · rw [← Pf.comp_f, κm_tr]
  · rw [← dR_naturality _ _ n (trm Dg u b n _) (trm Dg u b (n + 1) _)
      fun i => trδ Dg u b n (IsFiltered.leftToMax j k ≫ γ) i, trm_map_comp, Pf.comp_f, hγ, map_mul, Pf.Hom.s,
      Pf.mem_pFlatIdeal_iff_dvd]
    exact dvd_mul_right _ _
include hc hv in
theorem P.filt (h : ∀ j, P (u.app j)) : P v := by
  refine P.iff.2 fun E0 b => ⟨fun s hs z e => ?_, fun n s hs z e => ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surj z
    rw [d_mk, mk_eq_zero] at e
    obtain ⟨j, a', rfl, e'⟩ := lift Dg c hc u v hv b 0 a e
    have := (P.ex (hrep (u.app j) b) (h j)).h0 s hs (mk a') (by rw [d_mk, mk_eq_zero]; exact e')
    rw [smul_mk, mk_eq_zero] at this ⊢
    have := tIm (κm Dg c u v hv b 0 j) _ this
    rwa [map_mul, Pf.Hom.s] at this
  · obtain ⟨a, rfl⟩ := mk_surj z
    rw [d_mk, mk_eq_zero] at e
    obtain ⟨j, a', rfl, e'⟩ := lift Dg c hc u v hv b (n + 1) a e
    obtain ⟨w, hw⟩ := (P.ex (hrep (u.app j) b) (h j)).h1 n s hs (mk a') (by rw [d_mk, mk_eq_zero]; exact e')
    obtain ⟨w, rfl⟩ := mk_surj w
    refine ⟨mk ((κm Dg c u v hv b n j).f w), ?_⟩
    rw [d_mk, smul_mk, eq_comm, ← sub_eq_zero, ← mk_sub, mk_eq_zero]
    rw [d_mk, smul_mk, eq_comm, ← sub_eq_zero, ← mk_sub, mk_eq_zero] at hw
    have := tIm (κm Dg c u v hv b (n + 1) j) _ hw
    rwa [map_sub, map_mul, Pf.Hom.s, dR_naturality _ _ n _ _ (κδ Dg c u v hv b n j)] at this
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {C : Type 1} [Category.{0} C] {h h' h1 h2 : C ⥤ Type} {N : Fab C}
theorem freeAbelianFunctor_induction_on₂ {c : C} {P : (FreeAbelianFunctor.obj h).obj c → Prop} (x : (FreeAbelianFunctor.obj h).obj c) (h0 : P 0)
    (hg : ∀ z, P (gen z)) (hn : ∀ x, P x → P (-x)) (ha : ∀ x y, P x → P y → P (x + y)) : P x :=
  FreeAbelianGroup.induction_on x h0 (fun z => hg z.down) (fun x => hn _) ha
theorem freeAbelianFunctor_map_injective (ι : h ⟶ h') (c : C) (hι : Injective (ι.app c)) : Injective ((FreeAbelianFunctor.map ι).app c) := by
  by_cases e : Nonempty (h.obj c)
  · have := e
    let r : (FreeAbelianFunctor.obj h').obj c →+ (FreeAbelianFunctor.obj h).obj c := lft fun y => gen (Function.invFun (ι.app c) y)
    have : ∀ x, r ((FreeAbelianFunctor.map ι).app c x) = x := fun x => by
      refine freeAbelianFunctor_induction_on₂ (P := fun x => r ((FreeAbelianFunctor.map ι).app c x) = x) x (by simp) (fun z => ?_)
        (fun x e => by simp [e]) fun x y e e' => by simp [e, e']
      rw [map_gen]
      change lft _ (gen _) = _
      rw [freeAbelianLift_gen, Function.leftInverse_invFun hι z]
    exact fun x y e' => (this x).symm.trans ((congrArg r e').trans (this y))
  · intro x y _
    have : ∀ x : (FreeAbelianFunctor.obj h).obj c, x = 0 := fun x =>
      freeAbelianFunctor_induction_on₂ (P := fun x => x = 0) x rfl (fun z => (e ⟨z⟩).elim) (fun x e => by rw [e, neg_zero])
        fun x y e e' => by rw [e, e', add_zero]
    rw [this x, this y]
theorem freeAbelianFunctor_map_surjective (ι : h ⟶ h') (c : C) (hs : Surjective (ι.app c)) : Surjective ((FreeAbelianFunctor.map ι).app c) := by
  intro y
  refine freeAbelianFunctor_induction_on₂ (P := fun y => ∃ x, (FreeAbelianFunctor.map ι).app c x = y) y ⟨0, map_zero _⟩ (fun z => ?_) (fun x ⟨a, e⟩ => ⟨-a, by rw [map_neg, e]⟩)
    fun x y ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by rw [map_add, e, e']⟩
  obtain ⟨w, rfl⟩ := hs z
  exact ⟨gen w, rfl⟩
def typeFunctorSum (h1 h2 : C ⥤ Type) : C ⥤ Type where
  obj c := h1.obj c ⊕ h2.obj c
  map a := TypeCat.ofHom (Sum.map (h1.map a) (h2.map a))
  map_id c := by ext x; cases x <;> simp
  map_comp a a' := by ext x; cases x <;> simp
section
variable {c1 c2 : C} {z1 : h1.obj c1} {z2 : h2.obj c2} (u1 : Univ z1) (u2 : Univ z2)
include u1 u2
theorem sum_ext {φ ψ : FreeAbelianFunctor.obj (typeFunctorSum h1 h2) ⟶ N}
    (e1 : φ.app c1 (gen (Sum.inl z1)) = ψ.app c1 (gen (Sum.inl z1)))
    (e2 : φ.app c2 (gen (Sum.inr z2)) = ψ.app c2 (gen (Sum.inr z2))) : φ = ψ := freeAbelianFunctor_hom_ext₂ fun c z => by
  rcases z with z | z
  · obtain ⟨a, rfl, -⟩ := u1 c z
    exact (nat_gen φ a (h := typeFunctorSum h1 h2) (Sum.inl z1)).trans (by rw [e1]; exact (nat_gen ψ a _).symm)
  · obtain ⟨a, rfl, -⟩ := u2 c z
    exact (nat_gen φ a (h := typeFunctorSum h1 h2) (Sum.inr z2)).trans (by rw [e2]; exact (nat_gen ψ a _).symm)
theorem sum_ex (x1 : N.obj c1) (x2 : N.obj c2) : ∃ φ : FreeAbelianFunctor.obj (typeFunctorSum h1 h2) ⟶ N,
    φ.app c1 (gen (Sum.inl z1)) = x1 ∧ φ.app c2 (gen (Sum.inr z2)) = x2 := by
  choose a1 ha1 hu1 using u1
  choose a2 ha2 hu2 using u2
  refine ⟨ofFam (fun c z => Sum.elim (fun z => N.map (a1 c z) x1) (fun z => N.map (a2 c z) x2) z)
    fun {c c'} b z => ?_, ?_, ?_⟩
  · rcases z with z | z
    · change N.map (a1 c' (h1.map b z)) x1 = N.map b (N.map (a1 c z) x1)
      rw [← hu1 _ _ (a1 c z ≫ b) (by simp [ha1])]; simp
    · change N.map (a2 c' (h2.map b z)) x2 = N.map b (N.map (a2 c z) x2)
      rw [← hu2 _ _ (a2 c z ≫ b) (by simp [ha2])]; simp
  · rw [ofFam_gen]; change N.map (a1 c1 z1) x1 = x1; rw [← hu1 _ _ (𝟙 _) (by simp)]; simp
  · rw [ofFam_gen]; change N.map (a2 c2 z2) x2 = x2; rw [← hu2 _ _ (𝟙 _) (by simp)]; simp
theorem sum_proj : Projective (FreeAbelianFunctor.obj (typeFunctorSum h1 h2)) := ⟨fun {E X} f e _ => by
  obtain ⟨x1, hx1⟩ := (epi_iff e).1 inferInstance c1 (f.app c1 (gen (Sum.inl z1)))
  obtain ⟨x2, hx2⟩ := (epi_iff e).1 inferInstance c2 (f.app c2 (gen (Sum.inr z2)))
  obtain ⟨φ, h1, h2⟩ := sum_ex u1 u2 x1 x2
  exact ⟨φ, sum_ext u1 u2 (by rw [← hx1, ← h1]; rfl) (by rw [← hx2, ← h2]; rfl)⟩⟩
end
def hV (h : C ⥤ Type) (V : C → Prop) (hV : ∀ {c c'} (_ : c ⟶ c'), V c → V c') : C ⥤ Type where
  obj c := {z : h.obj c // V c}
  map a := TypeCat.ofHom fun z => ⟨h.map a z.1, hV a z.2⟩
variable {V1 V2 : C → Prop} (m1 : ∀ {c c'} (_ : c ⟶ c'), V1 c → V1 c')
  (m2 : ∀ {c c'} (_ : c ⟶ c'), V2 c → V2 c')
def ιU : typeFunctorSum (hV h V1 m1) (hV h V2 m2) ⟶ h where
  app c := TypeCat.ofHom (Sum.elim Subtype.val Subtype.val)
  naturality c c' a := by ext z; cases z <;> rfl
def fI : FreeAbelianFunctor.obj (hV h (fun c => V1 c ∧ V2 c) fun a e => ⟨m1 a e.1, m2 a e.2⟩) ⟶
    FreeAbelianFunctor.obj (typeFunctorSum (hV h V1 m1) (hV h V2 m2)) :=
  ofFam (fun c z => gen (h := typeFunctorSum (hV h V1 m1) (hV h V2 m2)) (Sum.inl ⟨z.1, z.2.1⟩) -
      gen (h := typeFunctorSum (hV h V1 m1) (hV h V2 m2)) (Sum.inr ⟨z.1, z.2.2⟩)) fun a z => by
    rw [map_sub, gen_map, gen_map]; rfl
theorem fI_app_gen (c : C) (z) : (fI m1 m2).app c (gen z) =
    gen (h := typeFunctorSum (hV h V1 m1) (hV h V2 m2)) (Sum.inl ⟨z.1, z.2.1⟩) - gen (Sum.inr ⟨z.1, z.2.2⟩) :=
  ofFam_gen _ _ _ _
theorem fg : fI m1 m2 ≫ FreeAbelianFunctor.map (ιU (h := h) m1 m2) = 0 := freeAbelianFunctor_hom_ext₂ fun c z => by
  change (FreeAbelianFunctor.map (ιU m1 m2)).app c ((fI m1 m2).app c (gen z)) = 0
  rw [fI_app_gen, map_sub, map_gen, map_gen]; exact sub_self _
def ιV (V : C → Prop) (m : ∀ {c c'} (_ : c ⟶ c'), V c → V c') : hV h V m ⟶ h where
  app c := TypeCat.ofHom Subtype.val
def typeFunctorSumInl : h1 ⟶ typeFunctorSum h1 h2 where
  app c := TypeCat.ofHom Sum.inl
def typeFunctorSumInr : h2 ⟶ typeFunctorSum h1 h2 where
  app c := TypeCat.ofHom Sum.inr
theorem mono_auxiliary_map : Mono (fI (h := h) m1 m2) := (mono_iff _).2 fun c x y e => by
  let p1 : (FreeAbelianFunctor.obj (typeFunctorSum (hV h V1 m1) (hV h V2 m2))).obj c →+ (FreeAbelianFunctor.obj h).obj c :=
    lft (Sum.elim (fun z => gen z.1) 0)
  have key : ∀ x, p1 ((fI m1 m2).app c x) = (FreeAbelianFunctor.map (ιV _ (fun a e => ⟨m1 a e.1, m2 a e.2⟩))).app c x :=
    fun x => by
      refine freeAbelianFunctor_induction_on₂ (P := fun x => p1 ((fI m1 m2).app c x) = (FreeAbelianFunctor.map (ιV _ _)).app c x) x (by simp)
        (fun z => ?_) (fun x e => by simp [e]) fun x y e e' => by simp [e, e']
      rw [fI_app_gen, map_sub]
      change lft _ (gen _) - lft _ (gen _) = gen _
      rw [freeAbelianLift_gen, freeAbelianLift_gen]; simp; rfl
  exact freeAbelianFunctor_map_injective _ c Subtype.val_injective ((key x).symm.trans ((congrArg p1 e).trans (key y)))
theorem fI_shortComplex_exact : (ShortComplex.mk (fI (h := h) m1 m2) (FreeAbelianFunctor.map (ιU m1 m2)) (fg m1 m2)).Exact := by
  refine exact_of_app _ fun c x e => ?_
  change (FreeAbelianFunctor.map (ιU m1 m2)).app c x = 0 at e
  change ∃ y, (fI m1 m2).app c y = x
  by_cases h1 : V1 c
  · let θ : (FreeAbelianFunctor.obj (typeFunctorSum (hV h V1 m1) (hV h V2 m2))).obj c →+
        (FreeAbelianFunctor.obj (hV h (fun c => V1 c ∧ V2 c) fun a e => ⟨m1 a e.1, m2 a e.2⟩)).obj c :=
      lft (Sum.elim 0 fun z => gen ⟨z.1, h1, z.2⟩)
    have key : ∀ x, ∃ y, x + (fI m1 m2).app c (θ x) = (FreeAbelianFunctor.map (typeFunctorSumInl (h2 := hV h V2 m2))).app c y := fun x => by
      refine freeAbelianFunctor_induction_on₂ (P := fun x => ∃ y, x + (fI m1 m2).app c (θ x) = (FreeAbelianFunctor.map typeFunctorSumInl).app c y) x
        ⟨0, by simp⟩ (fun z => ?_) (fun x ⟨y, e⟩ => ⟨-y, by simp only [map_neg, ← e]; abel⟩)
        fun x x' ⟨y, e⟩ ⟨y', e'⟩ => ⟨y + y', by simp only [map_add, ← e, ← e']; abel⟩
      rcases z with z | z
      · exact ⟨gen z, by change _ + (fI m1 m2).app c (lft _ (gen _)) = _; rw [freeAbelianLift_gen]; simp; rfl⟩
      · refine ⟨gen ⟨z.1, h1⟩, ?_⟩
        change _ + (fI m1 m2).app c (lft _ (gen _)) = _
        rw [freeAbelianLift_gen]; simp only [Sum.elim_inr, fI_app_gen]
        exact add_sub_cancel _ _
    obtain ⟨y, hy⟩ := key x
    have : (FreeAbelianFunctor.map (ιV V1 m1)).app c y = 0 := by
      have := congrArg ((FreeAbelianFunctor.map (ιU m1 m2)).app c) hy
      rw [map_add, e, zero_add] at this
      have e2 : ∀ w, (FreeAbelianFunctor.map (ιU m1 m2)).app c ((fI m1 m2).app c w) = 0 := fun w => by
        simpa using congrArg (fun φ : _ ⟶ FreeAbelianFunctor.obj h => φ.app c w) (fg (h := h) m1 m2)
      rw [e2] at this
      have hc : (FreeAbelianFunctor.map (ιU m1 m2)).app c ((FreeAbelianFunctor.map typeFunctorSumInl).app c y) = (FreeAbelianFunctor.map (ιV V1 m1)).app c y :=
        freeAbelianFunctor_induction_on₂ (P := fun y => (FreeAbelianFunctor.map (ιU m1 m2)).app c ((FreeAbelianFunctor.map typeFunctorSumInl).app c y) =
          (FreeAbelianFunctor.map (ιV V1 m1)).app c y) y (by simp) (fun z => rfl) (fun x e => by simp [e])
          fun x y e e' => by simp [e, e']
      exact hc.symm.trans this.symm
    rw [freeAbelianFunctor_map_injective _ c Subtype.val_injective (this.trans (map_zero _).symm), map_zero] at hy
    exact ⟨-θ x, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hy).symm⟩
  · have key : ∀ x, ∃ y, x = (FreeAbelianFunctor.map (typeFunctorSumInr (h1 := hV h V1 m1))).app c y := fun x => by
      refine freeAbelianFunctor_induction_on₂ (P := fun x => ∃ y, x = (FreeAbelianFunctor.map (typeFunctorSumInr (h1 := hV h V1 m1) (h2 := hV h V2 m2))).app c y)
        x ⟨0, by simp⟩ (fun z => ?_)
        (fun x ⟨y, e⟩ => ⟨-y, by simp [e]⟩) fun x x' ⟨y, e⟩ ⟨y', e'⟩ => ⟨y + y', by simp [e, e']⟩
      rcases z with z | z
      · exact (h1 z.2).elim
      · exact ⟨gen z, rfl⟩
    obtain ⟨y, rfl⟩ := key x
    have : (FreeAbelianFunctor.map (ιV V2 m2)).app c y = 0 := by
      refine Eq.trans ?_ e
      refine freeAbelianFunctor_induction_on₂ (P := fun y => (FreeAbelianFunctor.map (ιV V2 m2)).app c y =
        (FreeAbelianFunctor.map (ιU m1 m2)).app c ((FreeAbelianFunctor.map typeFunctorSumInr).app c y)) y (by simp) (fun z => rfl)
        (fun x e => by simp [e]) fun x y e e' => by simp [e, e']
    rw [freeAbelianFunctor_map_injective _ c Subtype.val_injective (this.trans (map_zero _).symm)]
    exact ⟨0, by simp⟩
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B B' : Pf p}
theorem receivesMapFrom_of_hom (a : B ⟶ B') {c c' : TorsionFreeUnder B} (m : c ⟶ c') : ReceivesMapFrom a c → ReceivesMapFrom a c' := fun ⟨y, e⟩ =>
  ⟨y ≫ m.1, by rw [← Category.assoc, e, m.2]⟩
theorem rat_uniq {a : B ⟶ B'} {R : Set (B.T × B.T)} (hR : Pf.IsRat a R) {E : Pf p} (hE : E.IsTiltParameterTorsionFree)
    {y y' : B' ⟶ E} (e : a ≫ y = a ≫ y') : y = y' := by
  obtain ⟨m, -, hm⟩ := hR.univ E hE (a ≫ y) fun r hr => by
    rw [Pf.comp_f, Pf.comp_f]; exact map_dvd _ (hR.dvd r hr)
  exact (hm y rfl).trans (hm y' e.symm).symm
variable (c0 : TorsionFreeUnder B)
structure CorepresentingData (a : B ⟶ B') (V : TorsionFreeUnder B → Prop) (m : ∀ {c c'} (_ : c ⟶ c'), V c → V c') where
  C : Pf p
  i : B' ⟶ C
  j : c0.E ⟶ C
  sq : IsPushout a c0.β i j
  c : TorsionFreeUnder B
  r : C ⟶ c.E
  hβ : c.β = c0.β ≫ j ≫ r
  ai : Pf.IsAlmostIsoModT r
  z : (hV (hD c0.β) V m).obj c
  hz : z.1.1 = j ≫ r
  univ : Univ z
theorem nonempty_corepresentingData (a : B ⟶ B') (R : Set (B.T × B.T)) (hR : Pf.IsRat a R) (V : TorsionFreeUnder B → Prop)
    (hV' : ∀ c, V c ↔ ReceivesMapFrom a c) (m : ∀ {c c'} (_ : c ⟶ c'), V c → V c') : Nonempty (CorepresentingData c0 a V m) := by
  have sq := IsPushout.of_hasPushout a c0.β
  obtain ⟨C', r, tf, -, -, ai, rat⟩ := PerfectRingCohomology.D.bar p (pushout a c0.β)
  let c : TorsionFreeUnder B := ⟨C', tf, c0.β ≫ pushout.inr _ _ ≫ r⟩
  have hv : V c := (hV' c).2 ⟨pushout.inl _ _ ≫ r, by rw [← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨_, _, _, sq, c, r, rfl, ai, ⟨⟨pushout.inr _ _ ≫ r, rfl⟩, hv⟩, rfl, fun c' y => ?_⟩⟩
  obtain ⟨y', hy'⟩ := (hV' c').1 y.2
  have e : a ≫ y' = c0.β ≫ y.1.1 := hy'.trans y.1.2.symm
  obtain ⟨n, hn, hu⟩ := rat.univ c'.E c'.tf (sq.desc y' y.1.1 e) (by simp)
  have hn2 : pushout.inr a c0.β ≫ r ≫ n = y.1.1 := by rw [hn, sq.inr_desc]
  refine ⟨⟨n, ?_⟩, Subtype.ext (Subtype.ext ?_), fun n' e' => Subtype.ext ?_⟩
  · change (c0.β ≫ pushout.inr _ _ ≫ r) ≫ n = c'.β
    rw [Category.assoc, Category.assoc, hn2]; exact y.1.2
  · change (pushout.inr _ _ ≫ r) ≫ n = y.1.1
    rw [Category.assoc, hn2]
  · have e1 : (pushout.inr a c0.β ≫ r) ≫ n'.1 = y.1.1 := congrArg (fun q => q.1.1) e'
    refine hu n'.1 (sq.hom_ext ?_ ?_)
    · refine rat_uniq hR c'.tf ?_
      rw [sq.inl_desc, hy', ← Category.assoc, sq.w, Category.assoc, ← Category.assoc (pushout.inr _ _) r, e1]
      exact y.1.2
    · rw [sq.inr_desc, ← e1, Category.assoc]
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B : Pf p} (L : B.LaurentCoverData) (c0 : TorsionFreeUnder B)
abbrev GG (B : Pf p) : Fab (TorsionFreeUnder B) := (ab (Fl p)).obj (TorsionFreeUnder.π B ⋙ F0 p)
theorem sc_app {h : TorsionFreeUnder B ⥤ Type} (φ : FreeAbelianFunctor.obj h ⟶ GG B) (r : Fl p) (c : TorsionFreeUnder B) (x) :
    (show (F0 p).obj c.E from ((φ ≫ sc (TorsionFreeUnder.π B ⋙ F0 p) r).app c x).down) =
      r • (show (F0 p).obj c.E from (φ.app c x).down) := rfl
theorem GG_map_up {c c' : TorsionFreeUnder B} (m : c ⟶ c') (w : (F0 p).obj c.E) :
    ((GG B).map m (ULift.up w)).down = (F0 p).map m.1 w := rfl
theorem v12 (c : TorsionFreeUnder B) : ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c ↔ ReceivesMapFrom (L.a1 ≫ L.b1) c := by
  constructor
  · rintro ⟨⟨y1, e1⟩, ⟨y2, e2⟩⟩
    obtain ⟨m, hm, -⟩ := L.r12.univ c.E c.tf c.β fun r hr => by
      rcases hr with rfl | rfl
      · rw [← e1, Pf.comp_f, Pf.comp_f]; exact map_dvd _ (L.r1.dvd _ rfl)
      · rw [← e2, Pf.comp_f, Pf.comp_f]; exact map_dvd _ (L.r2.dvd _ rfl)
    exact ⟨m, hm⟩
  · rintro ⟨y, e⟩
    exact ⟨⟨L.b1 ≫ y, by rw [← Category.assoc, e]⟩, ⟨L.b2 ≫ y, by rw [← Category.assoc, ← L.w, e]⟩⟩
variable (K1 : CorepresentingData c0 L.a1 (ReceivesMapFrom L.a1) (receivesMapFrom_of_hom L.a1)) (K2 : CorepresentingData c0 L.a2 (ReceivesMapFrom L.a2) (receivesMapFrom_of_hom L.a2))
  (K12 : CorepresentingData c0 (L.a1 ≫ L.b1) (fun c => ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c)
    fun a e => ⟨receivesMapFrom_of_hom L.a1 a e.1, receivesMapFrom_of_hom L.a2 a e.2⟩)
def b1' : K1.C ⟶ K12.C := K1.sq.desc (L.b1 ≫ K12.i) K12.j (by rw [← Category.assoc]; exact K12.sq.w)
def b2' : K2.C ⟶ K12.C := K2.sq.desc (L.b2 ≫ K12.i) K12.j (by rw [← Category.assoc, ← L.w]; exact K12.sq.w)
theorem j_b1 : K1.j ≫ b1' L c0 K1 K12 = K12.j := K1.sq.inr_desc _ _ _
theorem j_b2 : K2.j ≫ b2' L c0 K2 K12 = K12.j := K2.sq.inr_desc _ _ _
theorem mv (x : Fl p) (hx : nF x < 1) : Pf.AlmostExact K1.j K2.j (b1' L c0 K1 K12) (b2' L c0 K2 K12) x :=
  PerfectRingCohomology.D.universal_mayer_vietoris p B L K1.sq K2.sq (by rw [j_b1]; exact K12.sq) (by rw [j_b1, j_b2]) x hx
def m1 : K1.c ⟶ K12.c := (K1.univ K12.c ⟨K12.z.1, K12.z.2.1⟩).exists.choose
def m2 : K2.c ⟶ K12.c := (K2.univ K12.c ⟨K12.z.1, K12.z.2.2⟩).exists.choose
theorem m1_z : (hV (hD c0.β) _ (receivesMapFrom_of_hom L.a1)).map (m1 L c0 K1 K12) K1.z = ⟨K12.z.1, K12.z.2.1⟩ :=
  (K1.univ K12.c ⟨K12.z.1, K12.z.2.1⟩).exists.choose_spec
theorem m2_z : (hV (hD c0.β) _ (receivesMapFrom_of_hom L.a2)).map (m2 L c0 K2 K12) K2.z = ⟨K12.z.1, K12.z.2.2⟩ :=
  (K2.univ K12.c ⟨K12.z.1, K12.z.2.2⟩).exists.choose_spec
theorem i_b1 : K1.i ≫ b1' L c0 K1 K12 = L.b1 ≫ K12.i := K1.sq.inl_desc _ _ _
theorem i_b2 : K2.i ≫ b2' L c0 K2 K12 = L.b2 ≫ K12.i := K2.sq.inl_desc _ _ _
theorem r_m1 : K1.r ≫ (m1 L c0 K1 K12).1 = b1' L c0 K1 K12 ≫ K12.r := by
  have e : K1.j ≫ K1.r ≫ (m1 L c0 K1 K12).1 = K12.j ≫ K12.r := by
    have e2 : K1.z.1.1 ≫ (m1 L c0 K1 K12).1 = K12.z.1.1 := congrArg (fun q => q.1.1) (m1_z L c0 K1 K12)
    rw [← K12.hz, ← e2, K1.hz, Category.assoc]
  refine K1.sq.hom_ext (rat_uniq L.r1 K12.c.tf ?_) ?_
  · have l : L.a1 ≫ K1.i ≫ K1.r ≫ (m1 L c0 K1 K12).1 = c0.β ≫ K12.j ≫ K12.r := by
      rw [← Category.assoc, K1.sq.w, Category.assoc, e]
    have r : L.a1 ≫ K1.i ≫ b1' L c0 K1 K12 ≫ K12.r = c0.β ≫ K12.j ≫ K12.r := by
      rw [← Category.assoc K1.i, i_b1, Category.assoc, ← Category.assoc, ← Category.assoc, K12.sq.w,
        Category.assoc]
    exact l.trans r.symm
  · rw [e, ← Category.assoc, j_b1]
theorem r_m2 : K2.r ≫ (m2 L c0 K2 K12).1 = b2' L c0 K2 K12 ≫ K12.r := by
  have e : K2.j ≫ K2.r ≫ (m2 L c0 K2 K12).1 = K12.j ≫ K12.r := by
    have e2 : K2.z.1.1 ≫ (m2 L c0 K2 K12).1 = K12.z.1.1 := congrArg (fun q => q.1.1) (m2_z L c0 K2 K12)
    rw [← K12.hz, ← e2, K2.hz, Category.assoc]
  refine K2.sq.hom_ext (rat_uniq L.r2 K12.c.tf ?_) ?_
  · have l : L.a2 ≫ K2.i ≫ K2.r ≫ (m2 L c0 K2 K12).1 = c0.β ≫ K12.j ≫ K12.r := by
      rw [← Category.assoc, K2.sq.w, Category.assoc, e]
    have r : L.a2 ≫ K2.i ≫ b2' L c0 K2 K12 ≫ K12.r = c0.β ≫ K12.j ≫ K12.r := by
      rw [← Category.assoc K2.i, i_b2, Category.assoc, ← Category.assoc, ← L.w, ← Category.assoc, K12.sq.w,
        Category.assoc]
    exact l.trans r.symm
  · rw [e, ← Category.assoc, j_b2]
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B : Pf p} (L : B.LaurentCoverData) (c0 : TorsionFreeUnder B)
def vl {h : TorsionFreeUnder B ⥤ Type} (φ : FreeAbelianFunctor.obj h ⟶ GG B) (c : TorsionFreeUnder B) (x : (FreeAbelianFunctor.obj h).obj c) : (F0 p).obj c.E :=
  (φ.app c x).down
theorem vl_comp_sc {h : TorsionFreeUnder B ⥤ Type} (φ : FreeAbelianFunctor.obj h ⟶ GG B) (r : Fl p) (c : TorsionFreeUnder B) (x) :
    vl (φ ≫ sc (TorsionFreeUnder.π B ⋙ F0 p) r) c x = r • vl φ c x := rfl
theorem app_eq_of_value_eq {h : TorsionFreeUnder B ⥤ Type} {φ ψ : FreeAbelianFunctor.obj h ⟶ GG B} {c : TorsionFreeUnder B} {x} (e : vl φ c x = vl ψ c x) :
    φ.app c x = ψ.app c x := congrArg ULift.up e
def id0 : (hD c0.β).obj c0 := ⟨𝟙 _, Category.comp_id _⟩
theorem N1 (φ : FreeAbelianFunctor.obj (hD c0.β) ⟶ GG B) (c : TorsionFreeUnder B) (z : (hD c0.β).obj c) :
    vl φ c (gen z) = (F0 p).map z.1 (vl φ c0 (gen (id0 c0))) := by
  have e1 := nat_gen φ (⟨z.1, z.2⟩ : c0 ⟶ c) (id0 c0)
  have e2 : (hD c0.β).map (⟨z.1, z.2⟩ : c0 ⟶ c) (id0 c0) = z := Subtype.ext (Category.id_comp _)
  rw [e2] at e1
  exact congrArg ULift.down e1
theorem mk_eq {C : Pf p} {a b : C.T} : (mk a : (F0 p).obj C) = mk b ↔ a - b ∈ C.tI := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero]
variable (K1 : CorepresentingData c0 L.a1 (ReceivesMapFrom L.a1) (receivesMapFrom_of_hom L.a1)) (K2 : CorepresentingData c0 L.a2 (ReceivesMapFrom L.a2) (receivesMapFrom_of_hom L.a2))
  (K12 : CorepresentingData c0 (L.a1 ≫ L.b1) (fun c => ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c)
    fun a e => ⟨receivesMapFrom_of_hom L.a1 a e.1, receivesMapFrom_of_hom L.a2 a e.2⟩)
theorem app_comp {h h' : TorsionFreeUnder B ⥤ Type} (α : FreeAbelianFunctor.obj h ⟶ FreeAbelianFunctor.obj h') (φ : FreeAbelianFunctor.obj h' ⟶ GG B) (c : TorsionFreeUnder B) (x) :
    (α ≫ φ).app c x = φ.app c (α.app c x) := rfl
include K1 K2 K12 in
theorem H0 : ∀ s ∈ sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p, ∀ φ : FreeAbelianFunctor.obj (hD c0.β) ⟶ GG B,
    FreeAbelianFunctor.map (ιU (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2)) ≫ φ = 0 → φ ≫ s = 0 := by
  rintro _ ⟨s, hs, rfl⟩ φ e
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := sp0.three hs
  obtain ⟨e0, he0⟩ := mk_surj (vl φ c0 (gen (id0 c0)))
  have k1 : K1.r.f (K1.j.f e0) ∈ K1.c.E.tI := by
    have := congrArg (fun ψ => vl ψ K1.c (gen (Sum.inl K1.z))) e
    change vl φ K1.c (gen K1.z.1) = 0 at this
    rw [N1, ← he0, K1.hz, F0_mk, mk_eq_zero] at this; exact this
  have k2 : K2.r.f (K2.j.f e0) ∈ K2.c.E.tI := by
    have := congrArg (fun ψ => vl ψ K2.c (gen (Sum.inr K2.z))) e
    change vl φ K2.c (gen K2.z.1) = 0 at this
    rw [N1, ← he0, K2.hz, F0_mk, mk_eq_zero] at this; exact this
  have := (mv L c0 K1 K2 K12 a ha).inj (c0.E.s (b * c) * e0)
    (by
      have : K1.j.f (c0.E.s (b * c) * e0) = K1.C.s c * (K1.C.s b * K1.j.f e0) := by
        rw [map_mul, Pf.Hom.s, map_mul]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ (K1.ai.inj b hb _ k1))
    (by
      have : K2.j.f (c0.E.s (b * c) * e0) = K2.C.s b * (K2.C.s c * K2.j.f e0) := by
        rw [map_mul, Pf.Hom.s, map_mul]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ (K2.ai.inj c hc _ k2))
  refine (univ_id c0).ext (app_eq_of_value_eq ?_)
  rw [vl_comp_sc]
  change (a * b * c) • vl φ c0 (gen (id0 c0)) = 0
  rw [← he0, smul_mk, mk_eq_zero]
  have e3 : c0.E.s (a * b * c) * e0 = c0.E.s a * (c0.E.s (b * c) * e0) := by
    rw [map_mul, map_mul, map_mul]; ring
  rw [e3]; exact this
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime] {B : Pf p} (L : B.LaurentCoverData) (c0 : TorsionFreeUnder B)
variable (K1 : CorepresentingData c0 L.a1 (ReceivesMapFrom L.a1) (receivesMapFrom_of_hom L.a1)) (K2 : CorepresentingData c0 L.a2 (ReceivesMapFrom L.a2) (receivesMapFrom_of_hom L.a2))
  (K12 : CorepresentingData c0 (L.a1 ≫ L.b1) (fun c => ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c)
    fun a e => ⟨receivesMapFrom_of_hom L.a1 a e.1, receivesMapFrom_of_hom L.a2 a e.2⟩)
abbrev hS := typeFunctorSum (hV (hD c0.β) (ReceivesMapFrom L.a1) (receivesMapFrom_of_hom L.a1)) (hV (hD c0.β) (ReceivesMapFrom L.a2) (receivesMapFrom_of_hom L.a2))
theorem N2 (φ : FreeAbelianFunctor.obj (hS L c0) ⟶ GG B) :
    vl φ K12.c (gen (Sum.inl ⟨K12.z.1, K12.z.2.1⟩)) =
      (F0 p).map (m1 L c0 K1 K12).1 (vl φ K1.c (gen (Sum.inl K1.z))) := by
  have := nat_gen φ (m1 L c0 K1 K12) (h := hS L c0) (Sum.inl K1.z)
  rw [show (hS L c0).map (m1 L c0 K1 K12) (Sum.inl K1.z) = Sum.inl ⟨K12.z.1, K12.z.2.1⟩ from
    congrArg Sum.inl (m1_z L c0 K1 K12)] at this
  exact congrArg ULift.down this
theorem N3 (φ : FreeAbelianFunctor.obj (hS L c0) ⟶ GG B) :
    vl φ K12.c (gen (Sum.inr ⟨K12.z.1, K12.z.2.2⟩)) =
      (F0 p).map (m2 L c0 K2 K12).1 (vl φ K2.c (gen (Sum.inr K2.z))) := by
  have := nat_gen φ (m2 L c0 K2 K12) (h := hS L c0) (Sum.inr K2.z)
  rw [show (hS L c0).map (m2 L c0 K2 K12) (Sum.inr K2.z) = Sum.inr ⟨K12.z.1, K12.z.2.2⟩ from
    congrArg Sum.inr (m2_z L c0 K2 K12)] at this
  exact congrArg ULift.down this
theorem vl_fI_comp (φ : FreeAbelianFunctor.obj (hS L c0) ⟶ GG B) : vl (fI (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2) ≫ φ)
    K12.c (gen K12.z) = vl φ K12.c (gen (Sum.inl ⟨K12.z.1, K12.z.2.1⟩)) -
      vl φ K12.c (gen (Sum.inr ⟨K12.z.1, K12.z.2.2⟩)) := by
  change (φ.app K12.c ((fI _ _).app K12.c (gen K12.z))).down = _
  rw [fI_app_gen, map_sub]; rfl
theorem rm1 (e : K1.C.T) : (m1 L c0 K1 K12).1.f (K1.r.f e) = K12.r.f ((b1' L c0 K1 K12).f e) := by
  rw [← Pf.comp_f, r_m1, Pf.comp_f]
theorem rm2 (e : K2.C.T) : (m2 L c0 K2 K12).1.f (K2.r.f e) = K12.r.f ((b2' L c0 K2 K12).f e) := by
  rw [← Pf.comp_f, r_m2, Pf.comp_f]
include K1 K2 K12 in
theorem H1 : ∀ s ∈ sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p, ∀ φ : FreeAbelianFunctor.obj (hS L c0) ⟶ GG B,
    fI (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2) ≫ φ = 0 →
      ∃ ψ, φ ≫ s = FreeAbelianFunctor.map (ιU (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2)) ≫ ψ := by
  rintro _ ⟨s, hs, rfl⟩ φ e
  obtain ⟨a, ha, b, hb, rfl⟩ := sp0 s hs
  obtain ⟨e1, he1⟩ := mk_surj (vl φ K1.c (gen (Sum.inl K1.z)))
  obtain ⟨e2, he2⟩ := mk_surj (vl φ K2.c (gen (Sum.inr K2.z)))
  obtain ⟨e1', he1'⟩ := K1.ai.surj e1
  obtain ⟨e2', he2'⟩ := K2.ai.surj e2
  have k : K12.r.f ((b1' L c0 K1 K12).f e1' - (b2' L c0 K2 K12).f e2') ∈ K12.c.E.tI := by
    have : vl (fI (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2) ≫ φ) K12.c (gen K12.z) = 0 := by rw [e]; rfl
    rw [vl_fI_comp, N2 L c0 K1 K12, N3 L c0 K2 K12, ← he1, ← he2, F0_mk, F0_mk] at this
    change mk _ - mk _ = 0 at this
    rw [← mk_sub, mk_eq_zero] at this
    have h1 := tIm (m1 L c0 K1 K12).1 _ he1'
    have h2 := tIm (m2 L c0 K2 K12).1 _ he2'
    rw [map_sub, rm1] at h1
    rw [map_sub, rm2] at h2
    have := add_mem (sub_mem this h1) h2
    rw [map_sub]
    convert this using 1; ring
  obtain ⟨d, hd1, hd2⟩ := (mv L c0 K1 K2 K12 a ha).mid (K1.C.s b * e1') (K2.C.s b * e2') (by
    have := K12.ai.inj b hb _ k
    rw [map_mul, map_mul, Pf.Hom.s, Pf.Hom.s]
    convert this using 1; ring)
  obtain ⟨ψ, hψ⟩ := (univ_id c0).ex (N := GG B) (ULift.up (mk d))
  refine ⟨ψ, sum_ext K1.univ K2.univ (app_eq_of_value_eq ?_) (app_eq_of_value_eq ?_)⟩
  · rw [vl_comp_sc, ← he1, smul_mk]
    change _ = vl ψ K1.c (gen K1.z.1)
    rw [N1, show vl ψ c0 (gen (id0 c0)) = mk d from congrArg ULift.down hψ, K1.hz, F0_mk, mk_eq]
    have h1 := Ideal.mul_mem_left _ (K1.c.E.s (a * b)) he1'
    have h2 := tIm K1.r _ hd1
    have := add_mem h1 h2
    convert this using 1
    simp only [map_sub, map_mul, Pf.Hom.s, Pf.comp_f]; ring
  · rw [vl_comp_sc, ← he2, smul_mk]
    change _ = vl ψ K2.c (gen K2.z.1)
    rw [N1, show vl ψ c0 (gen (id0 c0)) = mk d from congrArg ULift.down hψ, K2.hz, F0_mk, mk_eq]
    have h1 := Ideal.mul_mem_left _ (K2.c.E.s (a * b)) he2'
    have h2 := tIm K2.r _ hd2
    have := add_mem h1 h2
    convert this using 1
    simp only [map_sub, map_mul, Pf.Hom.s, Pf.comp_f]; ring
include K1 K2 K12 in
theorem H2 : ∀ s ∈ sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p,
    ∀ φ : FreeAbelianFunctor.obj (hV (hD c0.β) (fun c => ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c)
      fun a e => ⟨receivesMapFrom_of_hom L.a1 a e.1, receivesMapFrom_of_hom L.a2 a e.2⟩) ⟶ GG B,
    ∃ ψ, φ ≫ s = fI (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2) ≫ ψ := by
  rintro _ ⟨a, ha, rfl⟩ φ
  obtain ⟨e0, he0⟩ := mk_surj (vl φ K12.c (gen K12.z))
  obtain ⟨e', he'⟩ := K12.ai.surj e0
  obtain ⟨c1, c2, hc⟩ := (mv L c0 K1 K2 K12 a ha).surj e'
  obtain ⟨ψ, h1, h2⟩ := sum_ex (N := GG B) K1.univ K2.univ (ULift.up (mk (K1.r.f c1))) (ULift.up (mk (K2.r.f c2)))
  refine ⟨ψ, K12.univ.ext (app_eq_of_value_eq ?_)⟩
  rw [vl_comp_sc, vl_fI_comp, N2 L c0 K1 K12, N3 L c0 K2 K12, show vl ψ K1.c (gen (Sum.inl K1.z)) = mk (K1.r.f c1) from
    congrArg ULift.down h1, show vl ψ K2.c (gen (Sum.inr K2.z)) = mk (K2.r.f c2) from congrArg ULift.down h2,
    F0_mk, F0_mk, rm1, rm2, ← he0, smul_mk, ← mk_sub, mk_eq]
  have h1 := Ideal.mul_mem_left _ (K12.c.E.s a) he'
  have h2 := tIm K12.r _ hc
  have := add_mem h1 h2
  convert this using 1
  simp only [map_sub, map_mul, Pf.Hom.s]; ring
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime]
theorem P.descent_of_local_sections {B Y : Pf p} (u : B ⟶ Y) (L : B.LaurentCoverData) (y1 : Y ⟶ L.B1) (y2 : Y ⟶ L.B2)
    (h1 : u ≫ y1 = L.a1) (h2 : u ≫ y2 = L.a2) : P u := by
  have hc : Cov (sc (TorsionFreeUnder.π B ⋙ F0 p) '' S0 p) (fun c => ReceivesMapFrom L.a1 c ∨ ReceivesMapFrom L.a2 c) := by
    refine Cov.trans' (sp0.spl _) cov_top fun c0 _ => ?_
    obtain ⟨K1⟩ := nonempty_corepresentingData c0 L.a1 _ L.r1 (ReceivesMapFrom L.a1) (fun _ => Iff.rfl) (receivesMapFrom_of_hom L.a1)
    obtain ⟨K2⟩ := nonempty_corepresentingData c0 L.a2 _ L.r2 (ReceivesMapFrom L.a2) (fun _ => Iff.rfl) (receivesMapFrom_of_hom L.a2)
    obtain ⟨K12⟩ := nonempty_corepresentingData c0 (L.a1 ≫ L.b1) _ L.r12 (fun c => ReceivesMapFrom L.a1 c ∧ ReceivesMapFrom L.a2 c) (v12 L)
      fun a e => ⟨receivesMapFrom_of_hom L.a1 a e.1, receivesMapFrom_of_hom L.a2 a e.2⟩
    have := K12.univ.proj
    have := sum_proj K1.univ K2.univ
    have := (univ_id c0).proj
    have := mono_auxiliary_map (h := hD c0.β) (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2)
    refine ⟨hD c0.β, id0 c0, FreeAbelianFunctor.obj (hS L c0), FreeAbelianFunctor.map (ιU (receivesMapFrom_of_hom L.a1) (receivesMapFrom_of_hom L.a2)), univ_id c0,
      fun c hc => freeAbelianFunctor_map_surjective _ c ?_, k_two (sp0.spl _) (fI_shortComplex_exact _ _) (H0 L c0 K1 K2 K12)
        (H1 L c0 K1 K2 K12) (H2 L c0 K1 K2 K12), fun N hN φ => Van.hom (fun c z => ?_) hN φ⟩
    · intro z
      rcases hc with h | h
      · exact ⟨Sum.inl ⟨z, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨z, h⟩, rfl⟩
    · rcases z with z | z
      · exact Or.inl z.2
      · exact Or.inr z.2
  refine hc.mono fun c h => ?_
  rcases h with ⟨z, e⟩ | ⟨z, e⟩
  · exact ⟨y1 ≫ z, by rw [← Category.assoc, h1, e]⟩
  · exact ⟨y2 ≫ z, by rw [← Category.assoc, h2, e]⟩
theorem P.closed : Pf.Closed (p := p) fun u => P u where
  comp u v hu hv := P.comp hu hv
  push sq h := P.push sq h
  filt := @fun J _ _ D c hc B u v hv h => P.filt D c hc u v hv h
  laurentCoverClosed u L y1 y2 h1 h2 := P.descent_of_local_sections u L y1 y2 h1 h2
  ff u hu := P.of_pure (Pf.pure_of_faithfullyFlat u hu)
  ai u hu := P.of_pure (Pf.pure_of_almostIso u hu)
theorem tau (B : Pf p) : ∃ (T : Pf p) (u : B ⟶ T), T.IsCompleteTotallyDisconnectedAIC ∧
    (∀ T' : Pf p, T'.IsCompleteTotallyDisconnectedAIC → ∀ b : B ⟶ T', ∃ c, u ≫ c = b) ∧ P u := by
  obtain ⟨T, u, h1, h2, h3⟩ := PerfectRingCohomology.D.tau p B
  exact ⟨T, u, h1, h2, h3 _ P.closed⟩
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B Y D : Pf p} (u : B ⟶ Y) (b : B ⟶ D)
def brr (A : Pf p) : Σ' (A' : Pf p) (r : A ⟶ A'), A'.IsTiltParameterTorsionFree ∧ Pf.IsRat r ∅ :=
  have h := PerfectRingCohomology.D.bar p A
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.2.2⟩
theorem existsUnique_torsionFree_desc {A : Pf p} {E : Pf p} (hE : E.IsTiltParameterTorsionFree) (f : A ⟶ E) : ∃! g : (brr A).1 ⟶ E, (brr A).2.1 ≫ g = f :=
  (brr A).2.2.2.univ E hE f (by simp)
def torsionFreeAmitsur : Rep u b where
  A n := (brr ((hrep u b).A n)).1
  δ n i := (existsUnique_torsionFree_desc (brr ((hrep u b).A (n + 1))).2.2.1 ((hrep u b).δ n i ≫ (brr _).2.1)).exists.choose
  x n := (hrep u b).x n ≫ (brr _).2.1
  y n i := (hrep u b).y n i ≫ (brr _).2.1
  w n i := by rw [← Category.assoc, Rep.w, Category.assoc]
  univ n E hE x' y' h := by
    obtain ⟨a, ⟨h1, h2⟩, hu⟩ := (hrep u b).univ n E hE x' y' h
    obtain ⟨g, hg, hgu⟩ := existsUnique_torsionFree_desc hE a
    refine ⟨g, ⟨by rw [Category.assoc, hg, h1], fun i => by rw [Category.assoc, hg, h2]⟩,
      fun g' e => hgu g' (hu _ ⟨by rw [← Category.assoc]; exact e.1, fun i => by
        rw [← Category.assoc]; exact e.2 i⟩)⟩
  hx n i := by
    rw [Category.assoc, (existsUnique_torsionFree_desc (brr ((hrep u b).A (n + 1))).2.2.1 _).exists.choose_spec, ← Category.assoc, Rep.hx]
  hy n i j := by
    rw [Category.assoc, (existsUnique_torsionFree_desc (brr ((hrep u b).A (n + 1))).2.2.1 _).exists.choose_spec, ← Category.assoc, Rep.hy]
theorem tf_trep_A (n : ℕ) : ((torsionFreeAmitsur u b).A n).IsTiltParameterTorsionFree := (brr _).2.2.1
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
abbrev πE (hX : PerfectTestObject p ⥤ Type) : hX.Elements ⥤ Pf p := CategoryOfElements.π hX ⋙ PerfectTestObject.pf p
variable {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B T : Pf p}
theorem hTE (c : hX.Elements) : ((πE hX).obj c).IsTiltParameterTorsionFree := c.1.tp.td.1
def corepresentationFamily (r : CorepresentationOver h B) : Fam (πE hX) h B := ⟨r.e, fun a y => r.nat a y⟩
def C1 (F : Pf p ⥤ ModuleCat.{0} R) (S : Set R) : Prop := ∀ B : Pf p, B.IsTiltParameterTorsionFree → ∃ (T : Pf p) (u : B ⟶ T),
  T.IsCompleteTotallyDisconnectedAIC ∧ (∀ T' : Pf p, T'.IsCompleteTotallyDisconnectedAIC → ∀ b : B ⟶ T', ∃ c, u ≫ c = b) ∧
  ∃ X : Rep u (𝟙 B), (∀ n, (X.A n).IsTiltParameterTorsionFree) ∧ X.CosimplicialExactUpTo F S
def TestObjectFullyFaithful (p : ℕ) [Fact p.Prime] : Prop := ∀ (c c' : PerfectTestObject p) (f : c.toPf ⟶ c'.toPf), ∃! a : c ⟶ c', a.f = f
variable (r : CorepresentationOver h B) {u : B ⟶ T} (X : Rep u (𝟙 B))
def amitsurNerveCorepresentation (n : ℕ) : CorepresentationOver (((corepresentationFamily r).rel u (𝟙 B)).N n) (X.A n) where
  e c q := X.en (corepresentationFamily r) hTE n c q
  nat a q := (X.fam (corepresentationFamily r) hTE n).nat a q
  bij c := by
    refine ⟨fun ⟨x, q⟩ ⟨x', q'⟩ e => ?_, fun m => ?_⟩
    · simp only at e
      have e1 : r.e (hX.elementsMk c x) q.1.1 = r.e (hX.elementsMk c x') q'.1.1 := by
        exact (X.x_comp_en (corepresentationFamily r) hTE n (hX.elementsMk c x) q).symm.trans
          ((congrArg (X.x n ≫ ·) e).trans (X.x_comp_en (corepresentationFamily r) hTE n (hX.elementsMk c x') q'))
      have e2 := (r.bij c).1 (a₁ := ⟨x, q.1.1⟩) (a₂ := ⟨x', q'.1.1⟩) e1
      obtain ⟨rfl, e3⟩ := Sigma.mk.inj_iff.1 e2
      have e4 : q.1.1 = q'.1.1 := eq_of_heq e3
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext e4 (funext fun i => ?_))))
      exact (X.vertex_comp_nerveMap (corepresentationFamily r) hTE n (hX.elementsMk c x) q i).symm.trans
        ((congrArg (X.y n i ≫ ·) e).trans (X.vertex_comp_nerveMap (corepresentationFamily r) hTE n (hX.elementsMk c x) q' i))
    · obtain ⟨⟨x, z⟩, hz⟩ := (r.bij c).2 (X.x n ≫ m)
      refine ⟨⟨x, ⟨(z, fun i => X.y n i ≫ m), fun i => ?_⟩⟩, ?_⟩
      · change u ≫ X.y n i ≫ m = 𝟙 B ≫ r.e (hX.elementsMk c x) z
        rw [← Category.assoc, X.w, Category.id_comp, Category.id_comp]; exact hz.symm
      · exact X.lift_eq_of_comp_eq (corepresentationFamily r) hTE n (hX.elementsMk c x) _ m hz.symm fun i => rfl
theorem amitsurNerveCorepresentation_fam (n : ℕ) : corepresentationFamily (amitsurNerveCorepresentation r X n) = X.fam (corepresentationFamily r) hTE n := rfl
theorem a0_ex (hB : B.IsTiltParameterTorsionFree) (h0 : (X.A 0).IsTiltParameterTorsionFree) : ∃ a0 : X.A 0 ⟶ B, X.x 0 ≫ a0 = 𝟙 B ∧ a0 ≫ X.x 0 = 𝟙 _ := by
  obtain ⟨a0, ⟨h1, -⟩, -⟩ := X.univ 0 B hB (𝟙 B) Fin.elim0 fun i => i.elim0
  obtain ⟨a', -, hu⟩ := X.univ 0 _ h0 (X.x 0) Fin.elim0 fun i => i.elim0
  exact ⟨a0, h1, (hu _ ⟨by rw [← Category.assoc, h1, Category.id_comp], fun i => i.elim0⟩).trans
    (hu _ ⟨Category.comp_id _, fun i => i.elim0⟩).symm⟩
theorem m1_ex (hT : T.IsTiltParameterTorsionFree) (h1 : (X.A 1).IsTiltParameterTorsionFree) : ∃ m : X.A 1 ⟶ T, X.x 1 ≫ m = u ∧ X.y 1 0 ≫ m = 𝟙 T ∧
    m ≫ X.y 1 0 = 𝟙 _ := by
  obtain ⟨m, ⟨e1, e2⟩, -⟩ := X.univ 1 T hT u (fun _ => 𝟙 T) fun i => by simp
  obtain ⟨a', -, hu⟩ := X.univ 1 _ h1 (X.x 1) (X.y 1) fun i => by rw [X.w, Category.id_comp]
  refine ⟨m, e1, e2 0, (hu _ ⟨?_, fun i => ?_⟩).trans (hu _ ⟨Category.comp_id _, fun i => Category.comp_id _⟩).symm⟩
  · rw [← Category.assoc, e1, X.w, Category.id_comp]
  · rw [← Category.assoc, e2, Category.id_comp, Subsingleton.elim i 0]
theorem Fam.j_app {C : Type 1} [Category.{0} C] {π : C ⥤ Pf p} {h : C ⥤ Type} {D : Pf p}
    (F : Pf p ⥤ ModuleCat.{0} R) (f : Fam π h D) (w : F.obj D) (c : C) (z : h.obj c) (e : f.j F w = 0) :
    F.map (f.e c z) w = 0 := by
  have := f.j_gen F w c z
  rw [e] at this
  exact (congrArg ULift.down this).symm
theorem corepresentationFamily_injectiveUpTo (F : Pf p ⥤ ModuleCat.{0} R) (S : Set R) (hC : C1 F S) (hU : PerfectRingCohomology.T.Untilt p) (hB : B.IsTiltParameterTorsionFree)
    (r : CorepresentationOver h B) : (corepresentationFamily r).InjectiveUpTo F S := by
  intro s hs w hw
  obtain ⟨T, u, hT, -, X, hXtf, hEx⟩ := hC B hB
  obtain ⟨cT, rfl⟩ := hU T hT
  obtain ⟨⟨x0, z0⟩, hz0⟩ := (r.bij cT).2 u
  have e1 : F.map u w = 0 := by
    have := Fam.j_app F (corepresentationFamily r) w (hX.elementsMk cT x0) z0 hw
    exact hz0 ▸ this
  obtain ⟨a0, ha0, -⟩ := a0_ex X hB (hXtf 0)
  obtain ⟨m, hm1, -, hm3⟩ := m1_ex X hT.td.1 (hXtf 1)
  have e2 : X.d F 0 ((F.map (X.x 0)) w) = 0 := by
    rw [Cos.d_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, ← ConcreteCategory.comp_apply,
      ← F.map_comp, X.hx, show X.x 1 = X.x 1 ≫ m ≫ X.y 1 0 by rw [hm3, Category.comp_id], ← Category.assoc,
      hm1, F.map_comp, ConcreteCategory.comp_apply, e1, map_zero]
  have := congrArg (F.map a0) (hEx.h0 s hs _ e2)
  rwa [map_smul, ← ConcreteCategory.comp_apply, ← F.map_comp, ha0, F.map_id, map_zero] at this
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p} (r : CorepresentationOver h B)
def prj {T : Pf p} (u : B ⟶ T) (n : ℕ) : ((corepresentationFamily r).rel u (𝟙 B)).N n ⟶ h where
  app c := TypeCat.ofHom fun q => q.1.1
theorem univ_q1 (hFF : TestObjectFullyFaithful p) {cT : PerfectTestObject p} (u : B ⟶ cT.toPf) {x0 : hX.obj cT} {z0 : h.obj (hX.elementsMk cT x0)}
    (hz0 : r.e (hX.elementsMk cT x0) z0 = u) :
    Univ (h := ((corepresentationFamily r).rel u (𝟙 B)).N 1) (c := (hX.elementsMk cT x0))
      ⟨(z0, fun _ => 𝟙 _), fun i => by change u ≫ 𝟙 _ = 𝟙 B ≫ r.e _ z0; simp [hz0]⟩ := by
  rintro @⟨c, x⟩ ⟨⟨z, y⟩, hq⟩
  obtain ⟨a, ha, hau⟩ := hFF cT c (y 0)
  have e1 : r.e (hX.elementsMk c (hX.map a x0)) (h.map ⟨a, rfl⟩ z0) = r.e (hX.elementsMk c x) z := by
    rw [r.nat]; change r.e _ z0 ≫ a.f = _; rw [hz0, ha]
    have := hq 0; change u ≫ y 0 = 𝟙 B ≫ r.e _ z at this; rw [this, Category.id_comp]
  obtain ⟨hx, e2⟩ := Sigma.mk.inj_iff.1 ((r.bij c).1 (a₁ := ⟨hX.map a x0, h.map ⟨a, rfl⟩ z0⟩)
    (a₂ := ⟨x, z⟩) e1)
  subst hx
  have e3 : h.map ⟨a, rfl⟩ z0 = z := eq_of_heq e2
  refine ⟨⟨a, rfl⟩, Subtype.ext (Prod.ext e3 (funext fun i => ?_)), fun a' e => CategoryTheory.Functor.Elements.hom_ext (hau _ ?_)⟩
  · rw [Subsingleton.elim i 0]; change 𝟙 _ ≫ a.f = _; rw [Category.id_comp, ha]
  · have := congrArg (fun q => q.1.2 0) e
    change 𝟙 _ ≫ a'.1.f = y 0 at this
    rwa [Category.id_comp] at this
theorem prj_d {T : Pf p} (u : B ⟶ T) : ((corepresentationFamily r).rel u (𝟙 B)).d 1 ≫ FreeAbelianFunctor.map (prj r u 1) = 0 :=
  freeAbelianFunctor_hom_ext₂ fun c q => by
    change (FreeAbelianFunctor.map (prj r u 1)).app c ((((corepresentationFamily r).rel u (𝟙 B)).d 1).app c (gen q)) = 0
    rw [Rel.d_gen, map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul, map_gen, map_gen]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
    exact add_neg_cancel _
theorem corepresentationFamily_surjectiveUpTo (F : Pf p ⥤ ModuleCat.{0} R) (S : Set R) (hS : EveryElementIsProduct S) (hC : C1 F S) (hU : PerfectRingCohomology.T.Untilt p)
    (hFF : TestObjectFullyFaithful p) (hB : B.IsTiltParameterTorsionFree) : (corepresentationFamily r).SurjectiveUpTo F S := by
  intro s hs φ
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hS.three hs
  obtain ⟨T, u, hT, hWI, X, hXtf, hEx⟩ := hC B hB
  obtain ⟨cT, rfl⟩ := hU T hT
  obtain ⟨⟨x0, z0⟩, hz0⟩ := (r.bij cT).2 u
  obtain ⟨m, hm1, hm2, -⟩ := m1_ex X hT.td.1 (hXtf 1)
  have U := univ_q1 r hFF u hz0
  have hen : X.en (corepresentationFamily r) hTE 1 (hX.elementsMk cT x0) ⟨(z0, fun _ => 𝟙 _), fun i => by
      change u ≫ 𝟙 _ = 𝟙 B ≫ r.e _ z0; simp [hz0]⟩ = m :=
    X.lift_eq_of_comp_eq (corepresentationFamily r) hTE 1 (hX.elementsMk cT x0) _ m (hm1.trans hz0.symm) fun i => by rw [Subsingleton.elim i 0, hm2]
  obtain ⟨w1, hw1⟩ := Fam.surjectiveUpTo_of_universal (X.fam (corepresentationFamily r) hTE 1) U (S := S) (F := F) (fun s _ v =>
    ⟨F.map (X.y 1 0) (s • v), by
      change F.map (X.en (corepresentationFamily r) hTE 1 _ _) _ = _
      rw [hen, ← ConcreteCategory.comp_apply, ← F.map_comp, hm2, F.map_id]; rfl⟩) a ha
    (FreeAbelianFunctor.map (prj r u 1) ≫ φ)
  have e2 : (X.fam (corepresentationFamily r) hTE 2).j F (X.d F 1 w1) = 0 := by
    rw [X.j_d, hw1, ← Category.assoc, ← Category.assoc, prj_d, CompatibilityTheory.CategoryTheory.Limits.zero_comp, CompatibilityTheory.CategoryTheory.Limits.zero_comp]
  have e3 := corepresentationFamily_injectiveUpTo F S hC hU (hXtf 2) (amitsurNerveCorepresentation r X 2) b hb _ e2
  rw [← map_smul] at e3
  obtain ⟨w0, hw0⟩ := hEx.h1 0 c hc _ e3
  obtain ⟨a0, ha0, ha0'⟩ := a0_ex X hB (hXtf 0)
  refine ⟨F.map a0 w0, ?_⟩
  have hepi : Epi (FreeAbelianFunctor.map (prj r u 1)) := (epi_iff _).2 fun c' => freeAbelianFunctor_map_surjective _ c' fun z => by
    obtain ⟨y, hy⟩ := hWI c'.1.toPf c'.1.tp (r.e c' z)
    exact ⟨⟨(z, fun _ => y), fun i => by change u ≫ y = 𝟙 B ≫ _; rw [hy, Category.id_comp]; rfl⟩, rfl⟩
  rw [← cancel_epi (FreeAbelianFunctor.map (prj r u 1))]
  have e4 : FreeAbelianFunctor.map (prj r u 1) ≫ (corepresentationFamily r).j F (F.map a0 w0) = (X.fam (corepresentationFamily r) hTE 1).j F (X.d F 0 w0) :=
    freeAbelianFunctor_hom_ext₂ fun c' q => by
      have key : a0 ≫ (corepresentationFamily r).e c' q.1.1 = X.δ 0 0 ≫ (X.fam (corepresentationFamily r) hTE 1).e c' q := by
        change a0 ≫ r.e c' q.1.1 = X.δ 0 0 ≫ X.en (corepresentationFamily r) hTE 1 c' q
        rw [← X.en_res_succAbove (corepresentationFamily r) hTE 0 c' q 0]
        exact (X.lift_eq_of_comp_eq (corepresentationFamily r) hTE 0 _ _ _ (by rw [← Category.assoc, ha0, Category.id_comp]; rfl)
          fun i => i.elim0).symm
      change ((corepresentationFamily r).j F (F.map a0 w0)).app c' (gen q.1.1) = _
      rw [Fam.j_gen, Fam.j_gen, Cos.d_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
        ← ConcreteCategory.comp_apply, ← F.map_comp, ← ConcreteCategory.comp_apply, ← F.map_comp, key]
  rw [e4, hw0, ← smul_assoc, smul_eq_mul, Fam.j_smul, hw1, Category.assoc, Category.assoc, ← sc_mul,
    show a * b * c = a * (c * b) by ring, sc_mul]
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
theorem K.iso {A : Type*} [Category A] [Abelian A] [HasExt.{2} A] {G X Y : A} {S : Set (G ⟶ G)}
    (e : X ≅ Y) {q : ℕ} (h : K.{2} S Y q) : K.{2} S X q := fun s hs y => by
  have : y = (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp y (zero_add q)) (zero_add q) := by
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  rw [this, Ext.comp_assoc_of_third_deg_zero, h s hs, Ext.comp_zero]
variable {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B T : Pf p}
def iso0 (r : CorepresentationOver h B) (u : B ⟶ T) : h ≅ ((corepresentationFamily r).rel u (𝟙 B)).N 0 :=
  NatIso.ofComponents (fun c => Equiv.toIso ⟨fun z => ⟨(z, Fin.elim0), fun i => i.elim0⟩, fun q => q.1.1,
    fun _ => rfl, fun q => Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))⟩) fun a => by
    ext z; exact Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
theorem k_gen (F : Pf p ⥤ ModuleCat.{0} R) (S : Set R) (hS : EveryElementIsProduct S) (hC : C1 F S) (hU : PerfectRingCohomology.T.Untilt p)
    (hFF : TestObjectFullyFaithful p) (i : ℕ) : ∀ (hX : PerfectTestObject p ⥤ Type) (h : hX.Elements ⥤ Type) (B : Pf p) (r : CorepresentationOver h B), B.IsTiltParameterTorsionFree →
      K.{2} (sc (onE hX F) '' S) (FreeAbelianFunctor.obj h) (i + 1) := by
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro hX h B r hB
  obtain ⟨T, u, hT, hWI, X, hXtf, hEx⟩ := hC B hB
  obtain ⟨cT, rfl⟩ := hU T hT
  obtain ⟨⟨x0, z0⟩, hz0⟩ := (r.bij cT).2 u
  have hP1 : Projective (((corepresentationFamily r).rel u (𝟙 B)).rs.P 1) := (univ_q1 r hFF u hz0).proj
  have hE : Epi (((corepresentationFamily r).rel u (𝟙 B)).rs.d 0) := (epi_iff _).2 fun c => Rel.surj _ c fun z => by
    obtain ⟨y, hy⟩ := hWI c.1.toPf c.1.tp (r.e c z)
    exact ⟨y, by change u ≫ y = 𝟙 B ≫ _; rw [hy, Category.id_comp]; rfl⟩
  have H := X.hex (corepresentationFamily r) hTE hS (fun n => corepresentationFamily_injectiveUpTo F S hC hU (hXtf n) (amitsurNerveCorepresentation r X n))
    (fun n => corepresentationFamily_surjectiveUpTo (amitsurNerveCorepresentation r X n) F S hS hC hU hFF (hXtf n)) hEx
  have := ExactChainComplex.cartan (R := ((corepresentationFamily r).rel u (𝟙 B)).rs) (hS.spl _) H i
    fun k hk m => IH k hk hX _ (X.A m) (amitsurNerveCorepresentation r X m) (hXtf m)
  exact K.iso (FreeAbelianFunctor.mapIso (iso0 r u)) this
variable [Algebra (Ainf p) R]
variable (p R) in
def AlmostScalars : Set R := {r | ∃ x : Fl p, nF x < 1 ∧ algebraMap (Ainf p) R (tm x) = r}
theorem almostScalars_every_element_is_product : EveryElementIsProduct (AlmostScalars p R) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := D.split hx
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [tiltTeichmuller_mul, map_mul]⟩
theorem mk₀_inj {A : Type*} [Category A] [Abelian A] [HasExt.{2} A] {X Y : A} {f g : X ⟶ Y}
    (e : (Ext.mk₀ f : Ext.{2} X Y 0) = Ext.mk₀ g) : f = g := (Ext.mk₀_bijective X Y).1 e
theorem good_of (F : Pf p ⥤ ModuleCat.{0} R) (hC : C1 F (AlmostScalars p R)) (hU : PerfectRingCohomology.T.Untilt p) (hFF : TestObjectFullyFaithful p) :
    Good F := by
  intro hX h B r hB
  refine ⟨fun q x hx y => k_gen F _ almostScalars_every_element_is_product hC hU hFF q hX h B r hB _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ y, ?_⟩
  let j : F.obj B →ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0 :=
    { toFun := fun b => Ext.mk₀ ((corepresentationFamily r).j F b)
      map_add' := fun b b' => by rw [Fam.j_add, Ext.mk₀_add]
      map_smul' := fun a b => by
        change _ = Ext.comp (Ext.mk₀ _) (Ext.mk₀ _) (add_zero 0)
        rw [Ext.mk₀_comp_mk₀, Fam.j_smul]; rfl }
  refine ⟨j, fun b c z => ?_, fun x hx => ⟨fun b e => ?_, fun z => ?_⟩⟩
  · have : Ext.homEquiv₀ (j b) = (corepresentationFamily r).j F b :=
      mk₀_inj (by rw [Ext.mk₀_homEquiv₀_apply]; rfl)
    rw [this]; exact Fam.j_gen F (corepresentationFamily r) b c z
  · refine corepresentationFamily_injectiveUpTo F _ hC hU hB r _ ⟨x, hx, rfl⟩ b (mk₀_inj ?_)
    rw [Ext.mk₀_zero]; exact e
  · obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    obtain ⟨w, hw⟩ := corepresentationFamily_surjectiveUpTo r F _ almostScalars_every_element_is_product hC hU hFF hB _ ⟨x, hx, rfl⟩ φ
    refine ⟨w, ?_⟩
    change Ext.mk₀ _ = Ext.comp (Ext.mk₀ _) (Ext.mk₀ _) (add_zero 0)
    rw [Ext.mk₀_comp_mk₀, hw]; rfl
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime]
theorem w_sub (B : Pf p) [Subsingleton B.T] : Subsingleton (WittVector p B.T) :=
  ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
theorem charP' (B : Pf p) [Nontrivial B.T] : CharP B.T p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast B.s p, CharP.cast_eq_zero, map_zero]
theorem w_dvd' (B : Pf p) (x : WittVector p B.T) (h : x.coeff 0 = 0) : ∃ y, x = (p : WittVector p B.T) * y := by
  rcases subsingleton_or_nontrivial B.T with hs | hs
  · exact ⟨0, (w_sub B).elim _ _⟩
  have := charP' B
  have e := WittVector.eq_iterate_verschiebung (n := 1) (x := x) (fun i hi => by
    rw [Nat.lt_one_iff.1 hi]; exact h)
  let z := x.shift 1
  let z' : WittVector p B.T := WittVector.mk p fun i => (Function.surjInv B.perf.2) (z.coeff i)
  have hz : WittVector.frobenius z' = z := by
    ext i
    rw [WittVector.coeff_frobenius_charP]
    exact Function.surjInv_eq B.perf.2 _
  refine ⟨z', ?_⟩
  rw [mul_comm, ← WittVector.verschiebung_frobenius, hz]
  exact e
theorem c0_add (B : Pf p) (x y : WittVector p B.T) : (x + y).coeff 0 = x.coeff 0 + y.coeff 0 :=
  map_add WittVector.constantCoeff x y
theorem c0_mul (B : Pf p) (x y : WittVector p B.T) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  map_mul WittVector.constantCoeff x y
theorem c0_p (B : Pf p) : ((p : WittVector p B.T)).coeff 0 = 0 := by
  rw [show ((p : WittVector p B.T)).coeff 0 = WittVector.constantCoeff (p : WittVector p B.T) from rfl,
    map_natCast, ← map_natCast B.s p, CharP.cast_eq_zero, map_zero]
variable (p) in
abbrev AinfDefiningIdeal : Ideal (Ainf p) := Ideal.span {(p : Ainf p), tm (pb p)}
def cw {B : Pf p} (w : B.W) : B.T := WittVector.constantCoeff (show WittVector p B.T from w)
theorem wittConstCoeff_add {B : Pf p} (x y : B.W) : cw (x + y) = cw x + cw y := map_add WittVector.constantCoeff _ _
theorem wittConstCoeff_sub {B : Pf p} (x y : B.W) : cw (x - y) = cw x - cw y := map_sub WittVector.constantCoeff _ _
theorem wittConstCoeff_mul {B : Pf p} (x y : B.W) : cw (x * y) = cw x * cw y := map_mul WittVector.constantCoeff _ _
theorem wittConstCoeff_smul {B : Pf p} (a : Ainf p) (w : B.W) : cw (a • w) = B.s (a.coeff 0) * cw w := by
  change WittVector.constantCoeff (WittVector.map B.s a * (show WittVector p B.T from w)) = _
  rw [map_mul]; congr 1
theorem coeff_zero_teichmuller_tilt (x : Fl p) : (tm x).coeff 0 = x := WittVector.teichmuller_coeff_zero _ _
theorem wittConstCoeff_mem_pFlatIdeal {B : Pf p} {w : B.W} (h : w ∈ (AinfDefiningIdeal p • ⊤ : Submodule (Ainf p) B.W)) : cw w ∈ B.tI := by
  refine Submodule.smul_induction_on h (fun a ha m _ => ?_) fun x y hx hy => ?_
  · obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.1 ha
    rw [wittConstCoeff_smul]
    have : (α * ↑p + β * tm (pb p) : Ainf p).coeff 0 = α.coeff 0 * 0 + β.coeff 0 * pb p := by
      rw [c0_add (Pf.O p), c0_mul (Pf.O p), c0_mul (Pf.O p), c0_p (Pf.O p), coeff_zero_teichmuller_tilt]
    rw [this, mul_zero, zero_add, map_mul, mul_assoc, mul_comm, B.htI]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  · rw [wittConstCoeff_add]; exact add_mem hx hy
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
attribute [local instance] alg
variable {p : ℕ} [Fact p.Prime]
@[instance_reducible] def modA (C : Pf p) : Module (Ainf p) ((F0 p).obj C) :=
  Module.compHom _ (WittVector.constantCoeff : Ainf p →+* Fl p)
attribute [local instance] modA
def Lw (C : Pf p) : C.W →ₗ[Ainf p] (F0 p).obj C where
  toFun w := mk (cw w)
  map_add' x y := by rw [wittConstCoeff_add]; rfl
  map_smul' a w := by rw [wittConstCoeff_smul]; rfl
def θl (C : Pf p) : (TiltModTFunctor p).obj C →ₗ[Ainf p] (F0 p).obj C :=
  Submodule.liftQ (AinfDefiningIdeal p • ⊤) (Lw C) fun w hw => by
    change mk (cw w) = 0; rw [mk_eq_zero]; exact wittConstCoeff_mem_pFlatIdeal hw
theorem θl_mk (C : Pf p) (w : C.W) :
    θl C (Submodule.Quotient.mk (p := (AinfDefiningIdeal p • ⊤ : Submodule (Ainf p) C.W)) w) = mk (cw w) := rfl
theorem smul_w (C : Pf p) (a : Ainf p) (w : C.W) :
    a • w = (show C.W from WittVector.map C.s a) * w := rfl
theorem cw_teichmuller (C : Pf p) (b : C.T) : cw (show C.W from WittVector.teichmuller p b) = b :=
  WittVector.teichmuller_coeff_zero p _
theorem θl_bij (C : Pf p) : Bijective (θl C) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
  · induction z using Submodule.Quotient.induction_on with
    | H w =>
    rw [θl_mk, mk_eq_zero, Pf.mem_pFlatIdeal_iff_dvd] at hz
    obtain ⟨c, hc⟩ := hz
    let v : C.W := (show C.W from w) - (show C.W from WittVector.teichmuller p (C.s (pb p)) * WittVector.teichmuller p c)
    have hv : (show WittVector p C.T from v).coeff 0 = 0 := by
      change cw v = 0
      rw [wittConstCoeff_sub, show cw (show C.W from WittVector.teichmuller p (C.s (pb p)) * WittVector.teichmuller p c) =
        C.s (pb p) * c from by
          change WittVector.constantCoeff (_ * _) = _
          rw [map_mul]; exact congrArg₂ (· * ·) (WittVector.teichmuller_coeff_zero p _)
            (WittVector.teichmuller_coeff_zero p _), hc, sub_self]
    obtain ⟨y, hy⟩ := w_dvd' C v hv
    rw [Submodule.Quotient.mk_eq_zero]
    have e : (show C.W from w) = (p : Ainf p) • (show C.W from y) +
        tm (pb p) • (show C.W from WittVector.teichmuller p c) := by
      rw [smul_w, smul_w, map_natCast, WittVector.map_teichmuller]
      have : (show C.W from (p : WittVector p C.T)) * (show C.W from y) = v := hy.symm
      rw [this]; exact (sub_add_cancel _ _).symm
    rw [show w = _ from e]
    exact add_mem (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial)
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) trivial)
  · obtain ⟨b, rfl⟩ := mk_surj z
    exact ⟨Submodule.Quotient.mk (show C.W from WittVector.teichmuller p b), by rw [θl_mk, cw_teichmuller]⟩
def θ (C : Pf p) : (TiltModTFunctor p).obj C ≃+ (F0 p).obj C := AddEquiv.ofBijective (θl C).toAddMonoidHom (θl_bij C)
theorem θ_nat {C C' : Pf p} (f : C ⟶ C') (z : (TiltModTFunctor p).obj C) : θ C' ((TiltModTFunctor p).map f z) = (F0 p).map f (θ C z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
  change θl C' (Submodule.Quotient.mk (WittVector.map f.f w)) = (F0 p).map f (θl C (Submodule.Quotient.mk w))
  rw [θl_mk, θl_mk, F0_mk]
  congr 1
theorem θ_smul (C : Pf p) (x : Fl p) (z : (TiltModTFunctor p).obj C) : θ C (tm x • z) = x • θ C z := by
  change θl C (tm x • z) = _
  rw [map_smul]
  change (WittVector.constantCoeff (tm x)) • θl C z = _
  rw [show WittVector.constantCoeff (tm x) = x from WittVector.teichmuller_coeff_zero p x]; rfl
end
end PerfectRingCohomology.E
end
section

open CategoryTheory CategoryTheory.Abelian Limits Function PadicHodge
set_option backward.isDefEq.respectTransparency false
namespace PerfectRingCohomology.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R']
theorem θd {F : Pf p ⥤ ModuleCat.{0} R} {F' : Pf p ⥤ ModuleCat.{0} R'} (X : Cos p)
    (θ : ∀ C, F.obj C ≃+ F'.obj C) (nat : ∀ {C C'} (f : C ⟶ C') z, θ C' (F.map f z) = F'.map f (θ C z))
    (n : ℕ) (z : F.obj (X.A n)) : θ _ (X.d F n z) = X.d F' n (θ _ z) := by
  rw [Cos.d_apply, Cos.d_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, nat]
theorem CosimplicialExactUpTo₂.transfer {F : Pf p ⥤ ModuleCat.{0} R} {F' : Pf p ⥤ ModuleCat.{0} R'} (X : Cos p)
    {S : Set R} {S' : Set R'} (θ : ∀ C, F.obj C ≃+ F'.obj C)
    (nat : ∀ {C C'} (f : C ⟶ C') z, θ C' (F.map f z) = F'.map f (θ C z))
    (hs : ∀ s ∈ S, ∃ s' ∈ S', ∀ C z, θ C (s • z) = s' • θ C z) (h : X.CosimplicialExactUpTo F' S') : X.CosimplicialExactUpTo F S := by
  refine ⟨fun s hs0 z e => ?_, fun n s hs0 z e => ?_⟩
  · obtain ⟨s', hs', hθ⟩ := hs s hs0
    have := h.h0 s' hs' (θ _ z) (by rw [← θd X θ nat, e, map_zero])
    rw [← hθ] at this; exact (map_eq_zero_iff _ (θ _).injective).1 this
  · obtain ⟨s', hs', hθ⟩ := hs s hs0
    obtain ⟨w, hw⟩ := h.h1 n s' hs' (θ _ z) (by rw [← θd X θ nat, e, map_zero])
    refine ⟨(θ _).symm w, (θ _).injective ?_⟩
    rw [θd X θ nat, AddEquiv.apply_symm_apply, hw, hθ]
theorem differential_finsupp_apply {F : Pf p ⥤ ModuleCat.{0} R} (X : Cos p) (J : Type) (n : ℕ) (z : J →₀ F.obj (X.A n)) (j : J) :
    (show J →₀ F.obj (X.A (n + 1)) from X.d (F ⋙ sf R J) n z) j = X.d F n (z j) := by
  rw [Cos.d_apply, Cos.d_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply]; rfl
theorem CosimplicialExactUpTo₂.sum {F : Pf p ⥤ ModuleCat.{0} R} (X : Cos p) {S : Set R} (J : Type) (h : X.CosimplicialExactUpTo F S) :
    X.CosimplicialExactUpTo (F ⋙ sf R J) S := by
  refine ⟨fun s hs z e => ?_, fun n s hs z e => ?_⟩
  · change J →₀ F.obj (X.A 0) at z
    change (s • z : J →₀ F.obj (X.A 0)) = 0
    refine Finsupp.ext fun j => ?_
    rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact h.h0 s hs (z j) (by rw [← differential_finsupp_apply]; exact congrArg (fun f : J →₀ _ => f j) e)
  · change J →₀ F.obj (X.A (n + 1)) at z
    have hz : ∀ j, ∃ w, X.d F n w = s • z j := fun j =>
      h.h1 n s hs (z j) (by rw [← differential_finsupp_apply]; exact congrArg (fun f : J →₀ _ => f j) e)
    choose w hw using hz
    classical
    let w' : J →₀ F.obj (X.A n) := Finsupp.ofSupportFinite (fun j => if z j = 0 then 0 else w j)
      (z.support.finite_toSet.subset fun j hj => by
        by_contra hn
        exact hj (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hn; simp [hn]))
    refine ⟨w', ?_⟩
    change (show J →₀ F.obj (X.A (n + 1)) from X.d (F ⋙ sf R J) n w') = (s • z : J →₀ F.obj (X.A (n + 1)))
    refine Finsupp.ext fun j => ?_
    rw [differential_finsupp_apply, Finsupp.smul_apply]
    change X.d F n (if z j = 0 then 0 else w j) = _
    split_ifs with h0
    · rw [map_zero, h0, smul_zero]
    · exact hw j
theorem amitsur_almostExact_modT_finsupp (J : Type) : C1 (TiltModTFunctor p ⋙ sf (Ainf p) J) (AlmostScalars p (Ainf p)) := by
  intro B hB
  obtain ⟨T, u, hT, hWI, hP⟩ := tau B
  refine ⟨T, u, hT, hWI, torsionFreeAmitsur u (𝟙 B), tf_trep_A u (𝟙 B), CosimplicialExactUpTo₂.sum _ J (CosimplicialExactUpTo₂.transfer _ θ θ_nat ?_
    (P.ex (torsionFreeAmitsur u (𝟙 B)) hP))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, fun C z => θ_smul C x z⟩
theorem good_modT_finsupp (J : Type) : Good (TiltModTFunctor p ⋙ sf (Ainf p) J) :=
  good_of _ (amitsur_almostExact_modT_finsupp J) PerfectRingCohomology.untilt fun c c' f => (PerfectRingCohomology.basic c).full c' f
end
end PerfectRingCohomology.E
end
