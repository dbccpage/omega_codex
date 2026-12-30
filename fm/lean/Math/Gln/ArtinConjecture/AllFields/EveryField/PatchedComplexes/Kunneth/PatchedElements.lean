import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteRankMaps
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Kunneth₂
open CategoryTheory MonoidalCategory Filter
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {j k : ℤ}
  {N : Type} [AddCommGroup N] [Module A N]
open Function

section
variable (v w : ∀ i, (Y i).X j)
theorem of_add : toPatched x Y j (fun i => v i + w i) = toPatched x Y j v + toPatched x Y j w :=
  letI := x.toAlgebra; TensorProduct.tmul_add (R := StageRingProduct R) (N := (ArtinAllFields.OperatorCalculus.pi Y).X j) (1 : A) v w
theorem of_smul (a : StageRingProduct R) : toPatched x Y j (fun i => a i • v i) = x a • toPatched x Y j v :=
  letI := x.toAlgebra; (TensorProduct.tmul_smul (R := StageRingProduct R) (N := (ArtinAllFields.OperatorCalculus.pi Y).X j) a (1 : A) v).trans (algebraMap_smul A a _).symm
theorem of_zero : toPatched x Y j (fun _ => 0) = 0 := (AddMonoidHom.mk' (toPatched x Y j) of_add).map_zero
theorem of_zsmul (a : ℤ) : toPatched x Y j (fun i => a • v i) = a • toPatched x Y j v := map_zsmul (AddMonoidHom.mk' (toPatched x Y j) of_add) a v
theorem of_sub : toPatched x Y j (fun i => v i - w i) = toPatched x Y j v - toPatched x Y j w := (AddMonoidHom.mk' (toPatched x Y j) of_add).map_sub v w
theorem of_sum {ι : Type} (s : Finset ι) (v : ι → ∀ i, (Y i).X j) : toPatched x Y j (fun i => ∑ l ∈ s, v l i) = ∑ l ∈ s, toPatched x Y j (v l) := by
  rw [← Finset.sum_fn]; exact map_sum (AddMonoidHom.mk' (toPatched x Y j) of_add) v s
theorem d_of : (((patchingFunctor x).obj Y).d j k).hom (toPatched x Y j v) = toPatched x Y k fun i => ((Y i).d j k).hom (v i) := rfl

variable (x) in
def pt : (∀ i, Y i ⟶ Y' i) →ₛₗ[x] (patchingFunctor x).obj Y ⟶ (patchingFunctor x).obj Y' := ⟨⟨fun f => (patchingFunctor x).map f, patF_map_add x⟩, patF_map_smul x⟩
theorem pt_of (f : ∀ i, Y i ⟶ Y' i) : ((pt x f).f j).hom (toPatched x Y j v) = toPatched x Y' j fun i => ((f i).f j).hom (v i) := rfl
theorem pt_comp {Z : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : ∀ i, Y i ⟶ Y' i) (g : ∀ i, Y' i ⟶ Z i) : pt x (fun i => f i ≫ g i) = pt x f ≫ pt x g :=
  (patchingFunctor x).map_comp (X := Y) (Y := Y') (Z := Z) f g
end

theorem of_surj (h : Surjective x) : Surjective (toPatched x Y j) := letI := x.toAlgebra; TensorProduct.mk_surjective (StageRingProduct R) ((ArtinAllFields.OperatorCalculus.pi Y).X j) A h

theorem of_lift (f : (∀ i, (Y i).X j) →ₛₗ[x] N) : ∃ F : ((patchingFunctor x).obj Y).X j →ₗ[A] N, ∀ v, F (toPatched x Y j v) = f v :=
  letI := x.toAlgebra
  letI := Module.compHom N x
  have : IsScalarTower (StageRingProduct R) A N := .of_algebraMap_smul fun _ _ => rfl
  ⟨LinearMap.liftBaseChange (R := StageRingProduct R) (M := (ArtinAllFields.OperatorCalculus.pi Y).X j) A ⟨f.1, f.2⟩, fun _ => one_smul A _⟩

variable (x) in
theorem of_map (f : ∀ i : StageIndex₂, (Y i).X j →ₗ[R i.1] (Y' i).X k) :
    ∃ F : ((patchingFunctor x).obj Y).X j →ₗ[A] ((patchingFunctor x).obj Y').X k, ∀ v, F (toPatched x Y j v) = toPatched x Y' k fun i => f i (v i) :=
  of_lift ⟨⟨fun v => toPatched x Y' k fun i => f i (v i), by simp [of_add]⟩, by simp [of_smul]⟩

theorem of_ker (h : Surjective x) {I : ∀ i : StageIndex₂, Ideal (R i.1)} (le : ∀ a, x a = 0 → ∀ᶠ i in StageUltrafilter₃, a i ∈ I i) {v} (z : toPatched x Y j v = 0) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, v i ∈ I i • (⊤ : Submodule (R i.1) ((Y i).X j)) := by
  have key {B M : Type} [CommRing B] [Algebra B A] [AddCommGroup M] [Module B M] (h : Surjective (Algebra.ofId B A)) (v : M) (z : (1 : A) ⊗ₜ[B] v = 0) :
      v ∈ RingHom.ker (Algebra.ofId B A) • (⊤ : Submodule B M) := by
    rw [← LinearMap.ker_tensorProductMk]
    simpa using congrArg ((Ideal.quotientKerAlgEquivOfSurjective h).symm.toLinearMap.rTensor M) z
  let _ := x.toAlgebra
  exact Submodule.smul_induction_on (key (B := StageRingProduct R) (M := ∀ i, (Y i).X j) h v z) (fun a m v _ => (le a m).mono fun i m => Submodule.smul_mem_smul m trivial)
    fun _ _ a b => (a.and b).mono fun _ m => add_mem m.1 m.2

variable (x) in
structure IsAdic (G : ∀ i : StageIndex₂, Ideal (R i.1)) : Prop where
  surj : Surjective x
  ring : ∀ a, x a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, a i ∈ G i ^ n
  of : ∀ Y j v, toPatched x Y j v = 0 ↔ ∀ n : ℕ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, v i ∈ G i ^ n • (⊤ : Submodule (R i.1) ((Y i).X j))

theorem exists_adic [IsLocalRing A] [IsNoetherianRing A] (l : Pat.IsLim StageUltrafilter₃ x) : ∃ G, IsAdic x G := by
  obtain ⟨G, hG⟩ : ∃ G : ∀ i : StageIndex₂, Ideal (R i.1), ∀ a, x a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, a i ∈ G i ^ n := have ⟨_, _, _, h⟩ := l.ker; ⟨_, h⟩
  refine ⟨G, l.surj, hG, fun Y j v => ⟨fun z n => of_ker l.surj (fun a e => (hG a).1 e n) z, fun h => ?_⟩⟩
  obtain ⟨J, t, m⟩ := Pat.diagonal l.free h
  obtain ⟨r, z, z0, sp⟩ := l.exists_gen (𝔟 := ⊥) (X := fun i => ↥(G i ^ J i)) (f := fun _ a => a.1) fun y =>
    (hG _).2 fun n => (t.eventually_ge_atTop n).mono fun i le => Ideal.pow_le_pow_right le (y i).2
  have ex (i) : ∃ w : Fin r → (Y i).X j, ∑ l, z l i • w l = v i := by
    refine Submodule.smul_induction_on (m i (by simp)) (fun a m v _ => ?_) ?_
    · obtain ⟨c, e : _ = a⟩ := Ideal.mem_span_range_iff_exists_fun.1 (sp i ⟨a, m⟩)
      exact ⟨(c · • v), by simp [← e, Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩
  choose w e using ex
  simp [← funext e, of_sum, of_smul, Ideal.mem_bot.1 (z0 _)]

theorem IsAdic.ae {G} (h : IsAdic x G) : FactorsThroughGerm x := fun a e => (h.ring a).2 fun _ => e.mono fun _ e => by simp [e]

theorem IsAdic.map {G} (h : IsAdic x G) (f : ∀ i, Y i ⟶ Y' i) : (pt x f).f j = 0 ↔
    ∀ n : ℕ, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ v, ((f i).f j).hom v ∈ G i ^ n • (⊤ : Submodule (R i.1) ((Y' i).X j)) := by
  simp only [ModuleCat.hom_ext_iff, LinearMap.ext_iff, (of_surj h.surj).forall, pt_of, ModuleCat.hom_zero, LinearMap.zero_apply, h.of]
  exact ⟨fun h n => Pat.los (h · n), fun h v n => (h n).mono fun i m => m _⟩

theorem uniform {C : StageIndex₂ → Type} [∀ i, Nonempty (C i)] (P : ℕ → ∀ i, ℕ → C i → Prop) (anti : Antitone P)
    (h : ∀ s : StageIndex₂ → ℕ, ∃ c : ∀ i, C i, ∀ n, ∀ᶠ i in StageUltrafilter₃, P n i (s i) (c i)) : ∃ c : ∀ i, ℕ → C i, ∀ n, ∀ᶠ i in StageUltrafilter₃, ∀ a, P n i a (c i a) := by
  obtain ⟨J, t, m⟩ := Pat.diagonal Pat.StageUltrafilter₃.free (P := fun i n => ∀ a, ∃ c, ∀ k < n, P k i a c) fun n => Pat.los fun s =>
    (h s).elim fun c k => (k n).mono fun i m => ⟨c i, fun _ l => anti l.le _ _ _ m⟩
  choose c k using fun i => m i (by simp)
  exact ⟨c, fun n => (t.eventually_gt_atTop n).mono fun i l a => k i a n l⟩

theorem above_patF (h : Surjective x) {t} (a : ∀ i, Above t (Y i)) : Above t ((patchingFunctor x).obj Y) :=
  fun j l => (of_surj h).forall.2 fun v => (congrArg _ (funext fun i => a i j l (v i))).trans of_zero

theorem fac_pt_of_surjective (h : Surjective x) {r} {f : ∀ i, Y i ⟶ Y i} (k : ∀ i, Fac r ((f i).f j)) : Fac r ((pt x f).f j) := by
  choose s t e using k
  choose F hF using fun l => of_lift (x := x) (Y := Y) (j := j)
    ⟨⟨fun v => x fun i => s i l (v i), fun _ _ => by simp only [Pi.add_apply, map_add]; exact x.map_add _ _⟩,
      fun _ _ => by simp only [Pi.smul_apply', map_smul]; exact x.map_mul _ _⟩
  exact ⟨F, fun l => toPatched x Y j (t · l), (of_surj h).forall.2 fun v => by simp [pt_of, e, of_sum, of_smul, hF]⟩

theorem htpy_pt_of_eventually (ae : FactorsThroughGerm x) {u : StageRingProduct R} {k : ℕ} {φ : ∀ i, Y i ⟶ Y i} (h : ∀ᶠ i in StageUltrafilter₃, Htpy (u i ^ k • 𝟙 _) (φ i)) : Htpy (x u ^ k • 𝟙 _) (pt x φ) := by
  rw [← map_pow, ← patF_map_scalar]; exact ae.map_htpy h

def IsFin (u : StageRingProduct R) (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) : Prop := ∀ J : ℤ, ∃ (k : ℕ) (φ : ∀ i, Y i ⟶ Y i),
  (∀ᶠ i in StageUltrafilter₃, Htpy (u i ^ k • 𝟙 _) (φ i)) ∧ ∀ j ≥ J, ∃ r, ∀ i, Fac r ((φ i).f j)

theorem isFin {u : StageRingProduct R} {t} (ab : ∀ i, Above t (Y i)) (pr : ∀ (i : StageIndex₂) j, Module.Projective (R i.1) ((Y i).X j))
    (h : ∀ (A : Type) [CommRing A] (x : StageRingProduct R →+* A), FactorsThroughGerm x → ∃ r, Betti (x u) ((patchingFunctor x).obj Y) r) : IsFin u Y := fun J => by
  obtain ⟨A, _, x, su, ker⟩ : ∃ (A : Type) (_ : CommRing A) (x : StageRingProduct R →+* A), Surjective x ∧ ∀ a, x a = 0 ↔ ∀ᶠ i in StageUltrafilter₃, a i = 0 :=
    let I (𝒰 : Filter StageIndex₂) : Ideal (StageRingProduct R) := ⟨⟨⟨{a | ∀ᶠ i in 𝒰, a i = 0}, fun a b => (Eventually.and a b).mono (by simp +contextual)⟩, by simp⟩,
      fun _ _ a => Eventually.mono a (by simp +contextual)⟩
    ⟨_, _, Ideal.Quotient.mk (I StageUltrafilter₃), Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨r, B⟩ := h A x fun a => (ker a).2
  induction J using down t with
  | top J l => exact ⟨0, fun _ => 𝟙 _, by simp [ho_eq], fun j k => ⟨0, fun i => ⟨0, 0, fun v => ab i j (by omega) v⟩⟩⟩
  | step j ih => ?_
  obtain ⟨k, φ, hφ, fin⟩ := ih
  obtain ⟨q, F⟩ := fin _ le_rfl
  obtain ⟨s₁, t₁, e₁⟩ := fac_pt_of_surjective su F
  obtain ⟨l, B⟩ := B j
  obtain ⟨a, b, s₂, t₂, e₂⟩ := rankAt_id_iff_exists_fac.1 B
  obtain ⟨y, hy : toPatched x Y j ∘ y = _⟩ := (of_surj su).comp_left (Fin.append (fun l => b.hom (t₁ l)) t₂)
  have sp : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ v, ∃ (w : _) (c : Fin (q + r j) → R i.1), ((Y i).d (j - 1) j).hom w + ∑ l, c l • y l i = ((u i ^ l • φ i).f j).hom v := Pat.los fun v => by
    obtain ⟨w, c, e⟩ : ∃ (w : _) (c : _ → A), (((patchingFunctor x).obj Y).d (j - 1) j).hom w + ∑ l, c l • (toPatched x Y j ∘ y) l = x u ^ l • ((pt x φ).f j).hom (toPatched x Y j v) := by
      rw [hy]
      generalize toPatched x Y j v = v
      refine ⟨a.hom (((pt x φ).f j).hom v), Fin.append (s₁ · ((((patchingFunctor x).obj Y).d j (j + 1)).hom v)) (s₂ · (((pt x φ).f j).hom v)), ?_⟩
      simp [Fin.sum_univ_add, ← e₂, d_map, e₁]
    obtain ⟨w, rfl⟩ := of_surj su w
    obtain ⟨c, rfl⟩ := su.comp_left c
    rw [← sub_eq_zero] at e
    simp only [Function.comp_apply, ← map_pow, d_of, pt_of, ← of_smul, ← of_sum, ← of_add, ← of_sub] at e
    exact (of_ker su (I := fun _ => ⊥) (fun a => (ker a).1) e).mono fun i m => ⟨w i, (c · i), by simpa [sub_eq_zero] using m⟩
  have ex (i : StageIndex₂) : ∃ ψ : Y i ⟶ Y i, Fac (q + r j) (ψ.f j) ∧ (RankAt (.id _) (u i ^ l • φ i) j (q + r j) → Htpy (u i ^ l • φ i) ψ) := by
    by_cases c : RankAt (.id _) (u i ^ l • φ i) j (q + r j)
    exacts [(rank_iff.1 c).imp fun _ h => ⟨h.2, fun _ => h.1⟩, ⟨0, ⟨0, 0, by simp⟩, (absurd · c)⟩]
  choose ψ fψ hψ using ex
  refine ⟨k + (l + k), fun i => φ i ≫ ψ i, ?_, fun n le => ?_⟩
  · filter_upwards [sp, hφ] with i s e
    simp [ho_eq, ← ho_eq.1 (hψ i (rank_proj _ s)), ← ho_eq.1 e]; module
  · obtain rfl | lt := le.eq_or_lt
    exacts [⟨_, fun i => (fψ i).pre _⟩, (fin n lt).imp fun _ h i => (h i).post _]

end ArtinAllFields.EF.Sh.Kunneth₂
