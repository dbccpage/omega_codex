import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.Completeness
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CompletedBaseChange.OrdinaryChains
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
namespace ArtinAllFields.Pat.Semi
open CategoryTheory ArtinAllFields.CyclicPatchedModules Function

section
variable {R : Type} [CommRing R] {s : R →+* R} {X : CyclicPatchedModules.Cx R} {f : ℕ}

abbrev SemilinearBlockMatrix (s : R →+* R) (X : CyclicPatchedModules.Cx R) : Type := ∀ i j, X.X i →ₛₗ[s] X.X j

structure SemilinearBruhat (I : Ideal R) (a : Fin (f + 1) → R) (c : ℕ) (M : Finset (Fin (f + 1)) → SemilinearBlockMatrix s X) : Prop where
  mem : ∀ i, a i ∈ I
  rel : ∀ (J : Finset _) (i j : ℤ), i + J.card + 1 = j → ∀ x, M J (i + 1) j (dif X i _ x) - (-1 : ℤ) ^ J.card • dif X (i + J.card) j (M J i _ x) =
    ∑ k ∈ Jᶜ, kosSign J k • M (insert k J) i j (a k • x)
  top : ∀ i j x, M .univ i j x = 0
  res : ∀ i x, M ∅ i i x - c • x ∈ I • (⊤ : Submodule R (X.X i))

def SInter (n : ℤ) (M : SemilinearBlockMatrix s X) (u v : X ⟶ X) : Prop := ∃ a b : SemilinearBlockMatrix s X, ∀ i j, i + n = j → ∀ x,
  M i j ((u.f i).hom x) - (v.f j).hom (M i j x) = dif X (j - 1) j (a i _ x) + b _ j (dif X i (i + 1) x)

def tw (M : SemilinearBlockMatrix s X) : Mat X ((twist s).obj X) := fun i j => ⟨⟨M i j, (M i j).map_add⟩, (M i j).map_smulₛₗ⟩

theorem SInter.inter {n M u v} (h : SInter (s := s) (X := X) n M u v) : Inter ⊥ n (tw M) u ((twist s).map v) := by
  obtain ⟨a, b, h⟩ := h
  refine inter_iff.2 fun i j e => ⟨tw a _ _, tw b _ _, ?_⟩
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero]
  exact LinearMap.ext (h i j e)

theorem SemilinearBruhat.bruhat {I a c} {M : Finset (Fin (f + 1)) → SemilinearBlockMatrix s X} (h : SemilinearBruhat I a c M) (inv : ∀ x, s (s x) = x) (cg : ∀ x, s x - x ∈ I) :
    IsBruhat s I a c fun J => tw (M J) := by
  refine ⟨inv, cg, h.mem, fun J i j e => LinearMap.ext fun x => ?_, funext₂ fun i j => LinearMap.ext (h.top i j), fun i x => ?_⟩
  · have key (Y : CyclicPatchedModules.Cx R) (N : Finset (Fin (f + 1)) → Mat X Y)
        (e : N J (i + 1) j (dif X i _ x) - (-1 : ℤ) ^ J.card • dif Y (i + J.card) j (N J i _ x) = ∑ k ∈ Jᶜ, kosSign J k • N (insert k J) i j (a k • x)) :
        CyclicPatchedModules.comm J.card (N J) i j x = (∑ k ∈ Jᶜ, (kosSign J k * a k) • N (insert k J) i j) x := by
      simpa [CyclicPatchedModules.comm, CyclicPatchedModules.comp, Units.smul_def, Int.coe_negOnePow_natCast, mul_smul, Int.cast_smul_eq_zsmul] using e
    exact key _ (fun J => tw (M J)) (h.rel J i j e x)
  · rw [Nat.cast_smul_eq_nsmul]; exact h.res i x

open Ch
theorem of_differentialGraded {P Q : Type} [AddCommGroup P] [Module R P] [DifferentialGrading P] [AddCommGroup Q] [Module R Q] [DifferentialGrading Q] (h : IsDifferentialGraded R P) (k : IsDifferentialGraded R Q)
    (η : Q →ₛₗ[s] P) (hom : IsHom 0 η) {I : Ideal R} {a : Fin (f + 1) → R} {c : R} {c' : ℕ} (hc : c - c' ∈ I) (M : Finset (Fin (f + 1)) → P →ₗ[R] Q)
    (mem : ∀ k, a k ∈ I) (deg : ∀ J, Deg (-J.card) (M J))
    (rel : ∀ J x, M J (d x) - (-1 : ℤ) ^ J.card • d (M J x) = ∑ k ∈ Jᶜ, ((-1) ^ (J.filter (· < k)).card * a k) • M (insert k J) x)
    (top : M .univ = 0) (res : ∀ x, η (M ∅ x) - c • x ∈ I • (⊤ : Submodule R P)) :
    ∃ N : _ → SemilinearBlockMatrix s h.cx, SemilinearBruhat I a c' N ∧ ∀ J : Finset _, J.card = f → ∀ (u v : Module.End R P) (w : Module.End R Q), IsHom 0 u → IsHom 0 v →
      (∀ x, v (η x) = η (w x)) → (∃ H : P →ₗ[R] Q, Deg (-f + 1) H ∧ ∀ x, M J (u x) - w (M J x) = H (d x) + (-1 : ℤ) ^ f • d (H x)) →
      SInter f (N J) (h.toHom h u) (h.toHom h v) := by
  obtain ⟨T, hT⟩ : ∃ T : (P →ₗ[R] Q) → SemilinearBlockMatrix s h.cx, ∀ {g : P →ₗ[R] Q} {e}, Deg e g → ∀ i j, j + e = i → ∀ x, h.val j (T g i j x) = η (g (h.val i x)) := by
    let θ (i) : k.cx.X i →ₛₗ[s] h.cx.X i := (η.comp (k.val i)).codRestrict (h.term i) fun x => (add_zero (-i) ▸ hom.deg (k.val_mem x) :)
    exact ⟨fun g i j => (θ j).comp (h.entry k g i j), fun hg i j e x => congrArg η (h.val_entry k hg e x)⟩
  have vd : ∀ i j, i + 1 = j → ∀ x, h.val j (dif h.cx i j x) = d (h.val i x) := fun i j e => h.val_d e
  have cm : ∀ x, d (η x) = η (d x) := fun x => by rw [hom.comm]
  refine ⟨fun J => T (M J), ⟨mem, fun J i j e x => h.val_injective ?_, fun i j x => h.val_injective ?_, fun i x => ?_⟩, ?_⟩
  · rw [map_sub, map_zsmul, hT (deg J) _ _ (by omega), vd _ _ rfl, vd _ _ e, hT (deg J) _ _ (by omega), cm, ← map_zsmul, ← map_sub, rel, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hl)
    rw [map_zsmul, hT (deg _) _ _ (by omega), ← Int.cast_smul_eq_zsmul R]
    simp [kosSign, mul_smul]
  · rw [top, hT (g := 0) (e := i - j) (fun _ _ _ => zero_mem _) _ _ (by omega)]; simp
  · let r : P →ₗ[R] h.cx.X i := (h.part (-i)).codRestrict (h.term i) (h.part_mem _)
    have hr (x) : r (h.val i x) = x := h.val_injective (h.part_self (h.val_mem x))
    rw [← hr (_ - _)]
    refine Submodule.smul_top_le_comap_smul_top I r ?_
    rw [map_sub, hT (deg ∅) _ _ (by simp)]
    simpa [sub_smul, Nat.cast_smul_eq_nsmul] using add_mem (res (h.val i x)) (Submodule.smul_mem_smul hc (Submodule.mem_top (x := h.val i x)))
  · rintro J hJ u v w hu hv vw ⟨H, dH, eH⟩
    refine ⟨fun i j => (-1 : ℤ) ^ f • T H i j, T H, fun i j e x => h.val_injective ?_⟩
    simp only [map_sub, map_add, LinearMap.smul_apply, map_zsmul, hT (deg J) i j (by omega), h.val_toHom h hu, h.val_toHom h hv,
      vd (j - 1) j (by omega), vd i _ rfl, hT dH i (j - 1) (by omega), hT dH (i + 1) j (by omega), cm, vw]
    rw [← map_sub, eH, map_add, map_zsmul, add_comm]

open ArtinAllFields.Cx
theorem of_stage {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
    {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {A : Set (Pos K)} (h : IsChar p S δ') (e : ∀ i x, δ i (Cx.part S x) = s (δ' i (Cx.part S x))) (hA : X.IsSupp S A)
    {I : Ideal R} (cg : ∀ r, s r - r ∈ I) {a : Fin (f + 1) → R} {c : R} {c' : ℕ} (hc : c - c' ∈ I) {A'}
    {M : _ → (X.ord S δ A' R).Ch →ₗ[R] (X.ord S δ' A' R).Ch} (B : X.IsBruhat S A' I a c M)
    (eq : ∀ δ : Fin N → (Af K)ˣ →* Rˣ, X.ord S δ A R = X.ord S δ A' R) :
    ∃ M : _ → SemilinearBlockMatrix s (ordinaryComplex X S δ A), SemilinearBruhat I a c' M ∧ ∀ J : Finset _, J.card = f →
      (∀ κ la, X.IsKernel κ → (∀ t U, s (κ t U) = κ t U) → IsClassFn S la → SInter f (M J) (ordinaryZetaOperator X S δ A S κ la) (ordinaryZetaOperator X S δ A S κ (s ∘ la))) ∧
      ∀ w ∉ S, ∀ m, SInter f (M J) (ordinaryHeckeOperator X S δ A w m) (ordinaryHeckeOperator X S δ A w m) := by
  obtain ⟨mem, -, deg, rel, top, res, hk, ze⟩ := B
  revert M
  rw [← eq δ, ← eq δ']
  intro M deg rel top res hk ze
  have ch := Ex.isChange_ord X A h e
  obtain ⟨L, hL, H⟩ := of_differentialGraded (isDG_ordinaryChains X S δ A) (isDG_ordinaryChains X S δ' A) _ (ch.isHom X.valid_sys X.valid_sys) hc M mem deg rel top
    (res s (change s.toSemilinearMap (X.ord S δ' A R) (X.ord S δ A R)).toAddMonoidHom cg fun g m => ⟨ch.sub [] g m, fun t => ch.of (s := t) m⟩)
  refine ⟨L, hL, fun J hJ => ⟨fun κ la hκ ec cl => ?_, fun v hv k => ?_⟩⟩
  · have ec : (s ∘ κ ·) = κ := funext₂ ec
    have z := Side.isStdZ h.lev h.nil hκ cl
    have z' := Side.isStdZ (la := s ∘ la) h.lev h.nil hκ (by
      obtain ⟨a, b, c⟩ := cl; exact ⟨a.comp s, by simp +contextual [b], by simp +contextual [c]⟩)
    have o (δ : Fin N → (Af K)ˣ →* Rˣ) : X.IsOrd S (X.ord S δ A R) := (Side.IsPair.sys _ A hA).mono subset_rfl h.lev.finite isLv_congruence_group
    have := z.change (o δ') (o δ) ch ch
    rw [show s ∘ (stdTest : Cx.Mat K N N → R) = stdTest from funext fun y => by simp [stdTest], ec] at this
    exact H J hJ _ _ _ (z.isHom (o δ)) (z'.isHom (o δ)) this (ze J hJ κ la hκ cl)
  · have a : (X.ord S δ' A R).IsMap (X.ord S δ' A R) id id _ := X.isMap_hecke h.lev hv hA k
    have b : (X.ord S δ A R).IsMap (X.ord S δ A R) id id _ := X.isMap_hecke h.lev hv hA k
    refine H J hJ (hecke v k _) (hecke v k _) (hecke v k _) (b.isHom X.valid_sys X.valid_sys) (b.isHom X.valid_sys X.valid_sys) (fun x => ?_)
      ⟨0, fun _ _ _ => zero_mem _, fun x => by simpa [sub_eq_zero] using LinearMap.congr_fun (hk J v hv k) x⟩
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t f m =>
      obtain rfl | ne := eq_or_ne t []
      · simp only [Sys.of_nil, map_zero]
      rw [hecke, hecke, ch.of m, a.map_of m, b.map_of (ch.sub t f m), ch.of (a.sub t ne f m)]
      congr 1; ext g
      simp only [heckeP, Function.comp_apply, Pi.smul_apply, HeckeOperators.heckeT_out, map_zsmul, map_sum]
end

open Ex
variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {𝒰 : Ultrafilter I}
  {x : (∀ i, A i) →+* Λ} {Y : ∀ i, CyclicPatchedModules.Cx (A i)} {s : ∀ i, A i →+* A i} {σ : Λ →+* Λ}

theorem limit (h : IsLim 𝒰 x) (e : ∀ a, (x fun i => s i (a i)) = σ (x a)) {𝔞 𝔟} (le : Into x 𝔞 𝔟) {f c : ℕ} (a : ∀ i, Fin (f + 1) → A i)
    (M : ∀ i, Finset (Fin (f + 1)) → SemilinearBlockMatrix (s i) (Y i)) (B : ∀ᶠ i in 𝒰, SemilinearBruhat (𝔞 i) (a i) c (M i)) :
    ∃ (b : Fin (f + 1) → Λ) (N : _ → SemilinearBlockMatrix σ (pat x Y)), SemilinearBruhat 𝔟 b c N ∧
      ∀ J n (u v : ∀ i, Y i ⟶ Y i), (∀ᶠ i in 𝒰, SInter n (M i J) (u i) (v i)) → SInter n (N J) (patchedMap x u) (patchedMap x v) := by
  have ex : ∀ (M : ∀ i, SemilinearBlockMatrix (s i) (Y i)) n k, ∃ N : (pat x Y).X n →ₛₗ[σ] (pat x Y).X k, ∀ m, N (toPatched₂ x Y n m) = toPatched₂ x Y k fun i => M i n k (m i) := by
    intro M n k
    let g : (∀ i, (Y i).X n) → (pat x Y).X k := fun m => toPatched₂ x Y k fun i => M i n k (m i)
    have g1 : ∀ m m', g (m + m') = g m + g m' := fun m m' => by simp only [g]; rw [← map_add]; congr 1; ext i; simp
    have g2 : ∀ (r : ∀ i, A i) m, g (r • m) = σ (x r) • g m := fun r m => by simp only [g]; rw [← e, ← LinearMap.map_smulₛₗ]; congr 1; ext i; simp
    obtain ⟨N, hN⟩ := (isTens_toPatched₂ (x := x) Y n).lift ((ModuleCat.restrictScalars σ).obj ((pat x Y).X k)) ⟨⟨g, g1⟩, g2⟩
    exact ⟨⟨⟨N, N.map_add⟩, N.map_smul⟩, hN⟩
  choose T hT using ex
  have D : ∀ n k m, dif (pat x Y) n k (toPatched₂ x Y n m) = toPatched₂ x Y k fun i => dif (Y i) n k (m i) := d_toPatched₂ Y
  have su := toPatched₂_surjective h Y
  classical
  refine ⟨fun k => x (a · k), fun J => T (M · J), ⟨fun k => ?_, fun J n k r => (su n).forall.2 fun m => ?_, fun n k => (su n).forall.2 fun m => ?_,
    fun n => (su n).forall.2 fun m => ?_⟩, fun J d u v H => ?_⟩
  · have : x (fun i => if a i k ∈ 𝔞 i then a i k else 0) = x (a · k) :=
      congr_vec (M := A) ⟨⟨x, x.map_add⟩, x.map_mul⟩ h (B.mono fun i b => if_pos (b.mem k))
    rw [← this]; exact le _ fun i => by split_ifs; exacts [‹_›, zero_mem _]
  · simp only [← (toPatched₂ x Y n).map_smulₛₗ, D, hT, ← map_zsmul (toPatched₂ x Y k), ← map_sum (toPatched₂ x Y k), ← map_sub (toPatched₂ x Y k)]
    exact congr_vec _ h (B.mono fun i b => by rw [Finset.sum_apply]; exact b.rel J n k r (m i))
  · rw [hT, ← map_zero (toPatched₂ x Y k)]; exact congr_vec _ h (B.mono fun i b => b.top n k _)
  · rw [hT, ← map_nsmul, ← map_sub]; exact mem_of_into _ h le (B.mono fun i b => b.res n _)
  · obtain ⟨a, H⟩ := Filter.skolem.1 H
    obtain ⟨b, H⟩ := Filter.skolem.1 H
    refine ⟨T a, T b, fun n k r => (su n).forall.2 fun m => ?_⟩
    simp only [map_toPatched₂, hT, D]
    rw [← map_sub, ← map_add]; exact congr_vec _ h (H.mono fun i b => b n k r _)
end ArtinAllFields.Pat.Semi
