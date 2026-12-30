import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.CompressionCoefficients
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Compression₂
open CategoryTheory IsLocalRing ArtinAllFields.OperatorCalculus.RieszCalculus
open Polynomial hiding X
variable {A R α : Type} [CommRing A] [CommRing R] {E X Y Z U : Cx A} {𝔟 : Ideal A} {S : ℤ → Finset α} {d : α → ℤ}
  {β : α → Mat E Y} {γ : α → Mat X E} {φ ψ : X ⟶ Y}

structure Thru (𝔟 : Ideal A) (S : ℤ → Finset α) (d : α → ℤ) (β : α → Mat E Y) (γ : α → Mat X E) (φ : X ⟶ Y) : Prop where
  out : ∀ a, IsChainMapMod 𝔟 (-d a) (β a)
  into : ∀ a, IsChainMapMod 𝔟 (d a) (γ a)
  eq : ∀ i, (φ.f i).hom - ∑ a ∈ S i, β a (i + d a) i ∘ₗ γ a i (i + d a) ∈ nulls X Y 𝔟 i i

theorem thru_iff : Thru 𝔟 S d β γ φ ↔ (∀ a, IsChainMapMod 𝔟 (-d a) (β a)) ∧ (∀ a, IsChainMapMod 𝔟 (d a) (γ a)) ∧
    Null 𝔟 0 (mat φ - fun i => ∑ a ∈ S i, (β a ∘[d a] γ a) i) := by
  simp only [null_iff, add_zero, forall_eq', Pi.sub_apply, mat_same, Finset.sum_apply]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

namespace Thru
variable (h : Thru 𝔟 S d β γ φ)
include h

theorem congr (e : OperatorCalculus.Htpy φ ψ) : Thru 𝔟 S d β γ ψ := ⟨h.1, h.2, fun i => by simpa using sub_mem (h.eq i) (htpy e 𝔟 i)⟩

theorem after (f : Y ⟶ Z) : ∃ β', Thru 𝔟 S d β' γ (φ ≫ f) :=
  ⟨_, fun a => (isCh_zero_mat f).comp (h.out a) (add_zero _), h.into, fun i => by
    ent post f (h.eq i) with [mat_comp_at _ _ (add_neg_cancel_right _ _), map_sum]⟩

theorem before (f : Z ⟶ X) : ∃ γ', Thru 𝔟 S d β γ' (f ≫ φ) :=
  ⟨_, h.out, fun a => (h.into a).comp (isCh_zero_mat f) (zero_add _), fun i => by ent pre f (h.eq i) with [comp_mat_at]⟩

theorem after' {f w} (c : ∀ a, Inter 𝔟 (-d a) (β a) w f) : ∃ γ', Thru 𝔟 S d β γ' (φ ≫ f) :=
  ⟨_, h.out, fun a => (isCh_zero_mat w).comp (h.into a) (add_zero _), fun i => by
    ent sub_mem (post f (h.eq i)) (Submodule.sum_mem _ (t := S i) fun a _ => (h.into a).pre_nulls ((c a).entry (i + d a) i) i)
      with [mat_comp_at _ _ rfl, map_sum, Finset.sum_sub_distrib]⟩

theorem before' {f w} (c : ∀ a, Inter 𝔟 (d a) (γ a) f w) : ∃ β', Thru 𝔟 S d β' γ (f ≫ φ) :=
  ⟨_, fun a => (h.out a).comp (isCh_zero_mat w) (zero_add _), h.into, fun i => by
    ent add_mem (pre f (h.eq i)) (Submodule.sum_mem _ (t := S i) fun a _ => (h.out a).post_nulls ((c a).entry i (i + d a)) i)
      with [comp_mat_at, Finset.sum_sub_distrib]⟩

theorem compress [IsLocalRing A] [IsNoetherianRing A] {e : E ⟶ E} {x : X ⟶ X} {y : Y ⟶ Y} {mE : OperatorCalculus.Model (maximalIdeal A) e}
    {mX : OperatorCalculus.Model (maximalIdeal A) x} {mY : OperatorCalculus.Model (maximalIdeal A) y} {β' : α → Mat mE.P mY.P} {γ' : α → Mat mX.P mE.P}
    (b : ∀ a, IsCompressionUpToNull mE mY 𝔟 (-d a) (β a) (β' a)) (c : ∀ a, IsCompressionUpToNull mX mE 𝔟 (d a) (γ a) (γ' a))
    (k : ∀ a, Eqv mE mY 𝔟 (-d a) (β a) ∨ Eqv mX mE 𝔟 (d a) (γ a)) : Thru 𝔟 S d β' γ' (mX.ι ≫ φ ≫ mY.π) :=
  ⟨fun a => (b a).ch, fun a => (c a).ch, fun i => by
    ent sub_mem (post mY.π (pre mX.ι (h.eq i))) (Submodule.sum_mem _ (t := S i) fun a _ => ((b a).comp (c a) (k a) (add_neg_cancel _)).eq.entry i i)
      with [cp, CyclicPatchedModules.comp, map_sum, Finset.sum_sub_distrib]⟩

end Thru

variable (X Y 𝔟) in
def rk (T : AddSubmonoid ℕ) (i j : ℤ) : Submodule A (X.X i →ₗ[A] Y.X j) where
  carrier := {f | ∃ r ∈ T, ∃ F : X.X i ⟶ Y.X j, HasRankModuloIdeal ⊥ r F ∧ f - F.hom ∈ nulls X Y 𝔟 i j}
  zero_mem' := ⟨0, zero_mem _, 0, .zero, by simp⟩
  add_mem' := fun ⟨_, a, _, b, c⟩ ⟨_, a', _, b', c'⟩ => ⟨_, add_mem a a', _, b.add b', by ent add_mem c c' with [ModuleCat.hom_add]⟩
  smul_mem' := fun t _ ⟨_, a, _, b, c⟩ => ⟨_, a, _, b.smul t, by ent Submodule.smul_mem _ t c with [ModuleCat.hom_smul]⟩

variable {T : AddSubmonoid ℕ} {M : Submonoid A[X]} {i : ℤ}

theorem mem_rk : (φ.f i).hom ∈ rk X Y 𝔟 T i i ↔ ∃ r ∈ T, HasRankModIdealHomotopy 𝔟 r φ i := by simp only [vanishesMod_iff_exists_sub_mem_nulls]; rfl

theorem le_rk {j} : nulls X Y 𝔟 i j ≤ rk X Y 𝔟 T i j := fun _ h => ⟨0, zero_mem _, 0, .zero, by simpa⟩

variable (𝔟 T M) in
def Kills (z : End X) : Prop := ∀ i, ∃ P ∈ M, ∃ r ∈ T, HasRankModIdealHomotopy 𝔟 r (aeval z P : End X) i

theorem Thru.kills (h : Thru 𝔟 S d β γ φ) {w : End E} (k : Kills 𝔟 T M w) (i) :
    ∃ P ∈ M, ∑ a ∈ S i, β a (i + d a) i ∘ₗ ((aeval w P : End E).f _).hom ∘ₗ γ a i (i + d a) ∈ rk X Y 𝔟 T i i := by
  choose P hP r hr k using k
  refine ⟨∏ a ∈ S i, P (i + d a), prod_mem fun _ _ => hP _, sum_mem fun a ha => ?_⟩
  obtain ⟨F, s, n⟩ := vanishesMod_iff_exists_sub_mem_nulls.1 ((k (i + d a)).dvd (Finset.dvd_prod_of_mem (fun a => P (i + d a)) ha))
  exact ⟨_, hr _, _, (s.post (ModuleCat.ofHom (β a (i + d a) i))).pre (ModuleCat.ofHom (γ a i (i + d a))), by
    ent (h.out a).post_nulls ((h.into a).pre_nulls n i) i with [ModuleCat.hom_ofHom]⟩

theorem Thru.kills_end {β : α → Mat E X} {z : End X} (h : Thru 𝔟 S d β γ z) {w : End E} (k : Kills 𝔟 T M w) (hM : Polynomial.X ∈ M)
    (c : ∀ a, Inter 𝔟 (d a) (γ a) z w) : Kills 𝔟 T M z := fun i => by
  obtain ⟨P, hP, k⟩ := h.kills k i
  refine ⟨_, mul_mem hM hP, mem_rk.1 ?_⟩
  rw [map_mul, aeval_X, End.mul_def]
  ent add_mem k (le_rk (add_mem (pre (aeval z P : End X) (h.eq i)) (Submodule.sum_mem _ (t := S i) fun a _ =>
    (h.out a).post_nulls ((inter_aeval (c a) P).entry i (i + d a)) i))) with [Finset.sum_sub_distrib]

theorem third {f : X ⟶ Y} {g : Y ⟶ Z} (sp : IsSplit f g) {x y z} (cf : x ≫ f = f ≫ y) (cg : y ≫ g = g ≫ z) {k : Z ⟶ U} {n n'}
    (h : HasRankModIdealHomotopy 𝔟 n x (i + 1)) (h' : HasRankModIdealHomotopy 𝔟 n' (g ≫ k) i) : HasRankModIdealHomotopy 𝔟 (n' + n) (z ≫ k) i := by
  obtain ⟨r, s, rf, gs, fr, gf⟩ := split sp
  obtain ⟨δ, ds⟩ : ∃ δ : Mat Z X, ∀ i j v, dif Y i j (s i v) = s j (dif Z i j v) + f.f j (δ i j v) :=
    ⟨fun i j => r j ∘ₗ dif Y i j ∘ₗ s i, by simp [fr, hom_dif, gs]⟩
  have dδ (i j l v) : dif X j l (δ i j v) = -δ j l (dif Z i j v) := by
    have := congrArg (fun y => r l (dif Y j l y)) (ds i j v)
    simp only [dif_dif] at this
    exact eq_neg_of_add_eq_zero_right (by simpa [ds, ← hom_dif, rf] using this.symm)
  obtain ⟨a, b, h⟩ := (hasRankModIdealHomotopy_iff (i₀ := i) (by omega) rfl).1 h
  obtain ⟨a', b', h'⟩ := (hasRankModIdealHomotopy_iff rfl rfl).1 h'
  let t : Z.X i ⟶ Y.X i := ModuleCat.ofHom ((y.f i).hom ∘ₗ s i - (f.f i).hom ∘ₗ a.hom ∘ₗ δ i _)
  refine (hasRankModIdealHomotopy_iff rfl rfl).2 ⟨t ≫ a', ModuleCat.ofHom ((y.f _).hom ∘ₗ s _ - (f.f _).hom ∘ₗ b.hom ∘ₗ δ (i + 1) _) ≫ b',
    ((h'.pre t).add ((h.pre (ModuleCat.ofHom (δ i (i + 1)))).post (f.f _ ≫ b'))).of_eq ?_⟩
  have cf (i v) : y.f i (f.f i v) = f.f i (x.f i v) := congr($(cf.symm).f i v)
  have cg (i v) : g.f i (y.f i v) = z.f i (g.f i v) := congr($(cg).f i v)
  have e (X : Cx A) (i j) : (X.d i j).hom = dif X i j := rfl
  ext v
  simp only [t, ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_ofHom, HomologicalComplex.comp_f, e, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.map_sub, LinearMap.map_add, LinearMap.map_neg, LinearMap.map_zero, ← hom_dif, ds, dδ, cf, cg, gs, gf]
  abel

theorem Thru.kills_pole {f : Z ⟶ X} {z : End Z} {x : End X} {y : End Y} (h : Thru 𝔟 S d β γ (φ ≫ y)) {w : End E} (k : Kills 𝔟 T M w)
    (hM : Polynomial.X ∈ M) (c : ∀ a, Inter 𝔟 (-d a) (β a) w y) (sp : IsSplit f φ) (cf : z ≫ f = f ≫ x) (cg : x ≫ φ = φ ≫ y)
    (kz : Kills 𝔟 T M z) : Kills 𝔟 T M y := fun i => by
  obtain ⟨P, hP, k⟩ := h.kills k i
  obtain ⟨Q, hQ, r, hr, kz⟩ := kz (i + 1)
  obtain ⟨r', hr', k⟩ : ∃ r ∈ T, HasRankModIdealHomotopy 𝔟 r (φ ≫ y ≫ (aeval y P : End Y)) i := mem_rk.1 (by
    ent add_mem k (le_rk (sub_mem (post (aeval y P : End Y) (h.eq i)) (Submodule.sum_mem _ (t := S i) fun a _ =>
      (h.into a).pre_nulls ((inter_aeval (c a) P).entry (i + d a) i) i))) with [map_sum, Finset.sum_sub_distrib])
  refine ⟨_, mul_mem (mul_mem hP hM) hQ, _, add_mem hr' hr, ?_⟩
  rw [map_mul, map_mul, aeval_X]
  exact third sp (comm_aeval cf Q) (comm_aeval cg Q) kz k

def polys (x : A →+* R) (t : Bool) : Submonoid A[X] where
  carrier := {P | ∃ (n : ℕ) (Q : A[X]), IsUnit (x (Q.coeff 0)) ∧ (t → Q ∈ C.range) ∧ .X ^ n * Q = P}
  one_mem' := ⟨0, 1, by simp, fun _ => one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨n, P, a, b, rfl⟩ ⟨m, Q, c, d, rfl⟩
    exact ⟨n + m, P * Q, by simp [a, c], fun t => mul_mem (b t) (d t), by ring⟩

theorem X_mem {x : A →+* R} {t} : Polynomial.X ∈ polys x t := ⟨1, 1, by simp, fun _ => one_mem _, by simp⟩

theorem riesz_iff {x : A →+* R} {z : End X} : OperatorCalculus.Riesz x z ↔ ∀ t : Bool, Kills (RingHom.ker x) (cond t ⊤ ⊥) (polys x t) z := by
  have e (n : ℕ) (a : A) : aeval z (.X ^ n * C a) = a • z ^ n := by rw [mul_comm, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]
  refine ⟨fun h t i => ?_, fun h i => ?_⟩
  · obtain ⟨n, ⟨r, a⟩, Q, u, b⟩ := h i
    cases t
    · obtain ⟨s, hs, k⟩ := rankAt_iff.1 b
      exact ⟨_, ⟨n, s • Q, by simp [hs, u], by simp, rfl⟩, 0, rfl, by rw [mul_smul_comm, map_smul, map_mul, aeval_X_pow]; exact k⟩
    · obtain ⟨s, hs, k⟩ := rankAt_iff.1 a
      exact ⟨_, ⟨n, C s, by simpa, by simp, rfl⟩, r, trivial, by rw [e]; exact k⟩
  · obtain ⟨_, ⟨n, Q, u, -, rfl⟩, r, hr, a⟩ := h false i
    obtain rfl : r = 0 := hr
    obtain ⟨_, ⟨m, P, v, c, rfl⟩, r, -, b⟩ := h true i
    obtain ⟨s, rfl⟩ := c rfl
    have a := a.dvd (mul_dvd_mul_right (pow_dvd_pow _ (le_max_left n m)) _)
    have b := b.dvd (mul_dvd_mul_right (pow_dvd_pow _ (le_max_right n m)) _)
    rw [map_mul, aeval_X_pow] at a
    rw [e] at b
    exact ⟨max n m, ⟨r, rankAt_iff.2 ⟨s, by simpa using v, b⟩⟩, Q, u, rankAt_iff.2 ⟨1, by simp, a.smul 1⟩⟩

section Frame
variable {r p : ℕ} {Φ : Frame r E X} {u : Fin (r + 1) → A} {g : ℤ} {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)} {f : Φ.FrameOperator} {b : ℤ → ℕ}
  (h : Φ.PreLaws p u g Z dZ)
include h

theorem polar_iff : f.IsPolar p u g b ↔
    (∀ s, ∃ k, Thru (spanPSupIU p u) (fun i => words r (b i)) (deg · + g) k (fun η => Φ.aug s ∘[deg η] word (Φ.capB s) η) (f.onB s)) ∧
    ∃ k, Thru (spanPSupIU p u) (fun i => words r (b i)) (g + r - deg ·) (fun η => word Φ.capX η ∘[-g - r] Φ.i₀) k (Φ.proj ≫ f.onX) := by
  have a (s η) := ((h.augmentation_compatibility s).mono le_sup_right).comp (isCh_deg_word (h.capB_isChainMap s) η) rfl
  have c (η) := (isCh_deg_word h.capX_isChainMap η).comp h.iZero_isChainMap (k := -(g + r - deg η))
  have e (η : List (Cap r)) : -(deg η + g) = -g - deg η := by omega
  simp only [thru_iff, a, c, e, implies_true, true_and, ← comp_assoc _ _ _ rfl]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem inter_end (z : f.IsZeta p u g) (s) :
    ∃ c : A, IsUnit c ∧ ∀ η, Inter (spanPSupIU p u) (deg η + g) (Φ.aug s ∘[deg η] word (Φ.capB s) η) (f.onB s) (c • f.onE) :=
  (z.aug s).imp fun _ k => ⟨k.1, fun η => (k.2.mono le_sup_right).comp (null_word (h.capB_isChainMap s) (h.capB_isChainMap s) (z.capB s) η)
    ((h.augmentation_compatibility s).mono le_sup_right) (isCh_deg_word (h.capB_isChainMap s) η)⟩

theorem inter_pole (z : f.IsZeta p u g) :
    ∃ c : A, IsUnit c ∧ ∀ η, Inter (spanPSupIU p u) (-(g + r - deg η)) (word Φ.capX η ∘[-g - r] Φ.i₀) (c • f.onE) f.onX :=
  z.i₀.imp fun _ k => ⟨k.1, fun η => Inter.comp (null_word h.capX_isChainMap h.capX_isChainMap z.capX η) k.2 (isCh_deg_word h.capX_isChainMap η) h.iZero_isChainMap⟩

end Frame
end ArtinAllFields.CyclicPatchedModules.Compression₂
