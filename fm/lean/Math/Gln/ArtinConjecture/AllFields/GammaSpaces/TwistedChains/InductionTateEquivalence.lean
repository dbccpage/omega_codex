import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.Induction
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
open CategoryTheory Limits Opposite Simplicial HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist
open Cell

variable {Γ Δ G A k : Type} [Group Γ] [Group Δ] [Group G] [Fintype G] [CommGroup A] [Field k] (χ : A →* k)

theorem finPd_of_trace {P Q : SingleObj G ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (i : P ⟶ Q) (hi : ∀ n, Function.Injective ((i.app (.star G)).f n))
    (θ : Q.obj (.star G) ⟶ Q.obj (.star G)) (h₀ : i.app _ ≫ θ = 0) (h : ∀ N (π : Q.obj (.star G) ⟶ N), i.app _ ≫ π = 0 →
      ∑ g : G, Q.map (X := .star G) (Y := .star G) g⁻¹ ≫ θ ≫ Q.map (X := .star G) (Y := .star G) g ≫ π = π) {d : ℕ}
    (hP : ∀ n, d < n → IsZero ((P.obj (.star G)).homology n)) (hQ : ∀ n, d < n → IsZero ((Q.obj (.star G)).homology n)) : ConeFiniteProjDim i := by
  have m (j) : Mono (i.app j) := mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).2 (hi n)
  have m : Mono i := NatTrans.mono_of_mono_app _
  obtain ⟨N, π, w, hS⟩ : ∃ N, ∃ (π : Q ⟶ N) (w : _), (ShortComplex.mk i π w).ShortExact := ⟨_, _, _, ⟨ShortComplex.exact_cokernel i⟩⟩
  have hS (j) := hS.map_of_exact ((evaluation _ _).obj j)
  have s : (ShortComplex.mk (i.app (.star G)) (π.app _) (congr_app w _)).ShortExact := hS _
  have : Epi (π.app (.star G)) := s.epi_g
  obtain ⟨τ, hτ⟩ : ∃ τ, π.app _ ≫ τ = θ ≫ π.app _ := s.exact.desc' (θ ≫ π.app _) ((reassoc_of% h₀) _ |>.trans zero_comp)
  refine (finPd_iff_coker hS).2 ⟨d + 1, FiniteProjectiveDimension₂.projectiveDimensionLE_of_trace (P := N) τ ?_ fun n hn => ?_⟩
  · have e (a b : SingleObj.star G ⟶ .star G) : π.app _ ≫ N.map a ≫ τ ≫ N.map b = Q.map a ≫ θ ≫ Q.map b ≫ π.app _ := by
      rw [← π.naturality_assoc, reassoc_of% hτ, π.naturality]
    rw [← cancel_epi (π.app _), Preadditive.comp_sum, Category.comp_id]
    exact (Finset.sum_congr rfl fun g _ => e _ _).trans (h _ _ (congr_app w _))
  · exact (exactAt_iff_isZero_homology _ _).2 ((s.homology_exact₃ n (n - 1) (show n - 1 + 1 = n by omega)).isZero_X₂
      ((hQ n (by omega)).eq_of_src _ _) ((hP _ (by omega)).eq_of_tgt _ _))

theorem exists_weight {Q : Type} [MulAction G Q] (o : Q) (ho : ∀ g : G, g • o = o) (fr : ∀ (g : G) q, g ≠ 1 → g • q = q → q = o) :
    ∃ w : Q → k, w o = 0 ∧ ∀ q ≠ o, ∑ g : G, w (g⁻¹ • q) = 1 := by
  classical
  obtain ⟨r, h₁, h₂⟩ : ∃ r : Q → Q, (∀ (g : G) q, r (g • q) = r q) ∧ ∀ q, ∃ g : G, g • q = r q :=
    ⟨fun q => (_root_.Quotient.mk (MulAction.orbitRel G Q) q).out, fun g q => congrArg _ (_root_.Quotient.sound ⟨g, rfl⟩),
      Quotient.mk_out (s := MulAction.orbitRel G Q)⟩
  refine ⟨fun q => if q ≠ o ∧ r q = q then 1 else 0, by simp, fun q hq => ?_⟩
  obtain ⟨a, ha⟩ := h₂ q
  have e (g : G) : g⁻¹ • q ≠ o ∧ r (g⁻¹ • q) = g⁻¹ • q ↔ g = a⁻¹ := by
    rw [Ne, inv_smul_eq_iff, ho, h₁, ← ha, eq_inv_smul_iff, smul_smul, ← mul_eq_one_iff_eq_inv]
    exact ⟨fun h => by_contra fun n => hq (fr _ _ n h.2), fun h => ⟨hq, by rw [h, one_smul]⟩⟩
  simp only [e]
  simp

theorem finPd_of_components {Y B : SimplicialGSet (Δ × A)} (i : Y ⟶ B) (hi : ∀ n, Function.Injective (i.f (n := n))) {d : ℕ} (hY : Dim Y d) (hB : Dim B d)
    (v : G →* Δ) (w : ∀ n, B.S n → k) (w₁ : ∀ n m (θ : m ⟶ n) x, w m (B.face θ x) = w n x) (w₂ : ∀ n (a : A) x, w n (((1 : Δ), a) • x) = w n x)
    (w₃ : ∀ n y, w n (i.f y) = 0) (w₄ : ∀ n x, (∃ y, i.f y = x) ∨ ∑ g, w n ((v g⁻¹, (1 : A)) • (x : B.S n)) = 1) :
    ConeFiniteProjDim (Functor.whiskerLeft v.toFunctor ((twistedChainsDiagram χ _).map (toK.map i))) := by
  have ext {X : SimplicialGSet (Δ × A)} {n N} {a b : ((C χ).obj X).X n ⟶ N} (h : ∀ x, a (gen χ X x) = b (gen χ X x)) : a = b := ModuleCat.hom_ext (Cell.lin_ext h)
  obtain ⟨θ, hθ⟩ : ∃ θ : (C χ).obj B ⟶ (C χ).obj B, ∀ n x, θ.f n (gen χ B x) = w _ x • gen χ B x := by
    choose l hl using fun n : ℕ => Cell.exists_lift χ B (fun x => w ⦋n⦌ x • gen χ B x) fun a x => by rw [w₂, gen_smul, smul_comm]
    refine ⟨⟨fun n => ModuleCat.ofHom (l n), ?_⟩, hl⟩
    rintro _ n rfl
    refine ext fun x => ?_
    change ((C χ).obj B).d _ _ (l _ (gen χ B x)) = l n (((C χ).obj B).d _ _ (gen χ B x))
    rw [hl, map_smul, d_gen, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hl, w₁, smul_comm]
  have h₀ : (C χ).map i ≫ θ = 0 := hom_ext _ _ fun n => ext (by simp [hθ, w₃])
  have h (N) (π : (C χ).obj B ⟶ N) (e : (C χ).map i ≫ π = 0) : ∑ g, twistedChainAction χ B (v g⁻¹) ≫ θ ≫ twistedChainAction χ B (v g) ≫ π = π := by
    refine hom_ext _ _ fun n => ((HomologicalComplex.eval _ _ n).map_sum _ _).trans (?_ : ∑ g, (twistedChainAction χ B (v g⁻¹) ≫ θ ≫ twistedChainAction χ B (v g) ≫ π).f n = π.f n)
    refine ext fun x => ?_
    suffices (∑ g, w _ ((v g⁻¹, (1 : A)) • x)) • π.f n (gen χ B x) = π.f n (gen χ B x) by
      simpa [hθ, smul_smul, Finset.sum_smul, Prod.mk_one_one] using this
    obtain ⟨y, rfl⟩ | h := w₄ _ x
    · rw [show π.f n (gen χ B (i.f y)) = 0 by simpa using congrArg (·.f n (gen χ Y y)) e, smul_zero]
    · rw [h, one_smul]
  exact finPd_of_trace _ (fun n => map_injective χ i (hi _)) θ h₀ h (fun n => hY.isZero χ) fun n => hB.isZero χ

theorem Cosets.finPd {p : ℕ} [hp : Fact p.Prime] {u : Δ →* Γ} (S : Cosets u) {c : Δ} (hc : orderOf c = p)
    (hfix : ∀ x : Γ, x⁻¹ * u c * x ∈ u.range → x ∈ u.range) {Y : SimplicialGSet (Δ × A)} {d : ℕ} (hY : Dim Y d) :
    ConeFiniteProjDim (Functor.whiskerLeft (cyc c) ((twistedChainsDiagram χ _).map (toK.map (S.incl Y)))) := by
  have card : Nat.card (Subgroup.zpowers c) = p := (Nat.card_zpowers c).trans hc
  have : Finite (Subgroup.zpowers c) := Nat.finite_of_card_ne_zero (card ▸ hp.out.ne_zero)
  have := Fintype.ofFinite (Subgroup.zpowers c)
  let := MulAction.compHom S.Q (u.comp (Subgroup.zpowers c).subtype)
  obtain ⟨w, w₀, w₁⟩ := exists_weight (G := Subgroup.zpowers c) (k := k) S.o (fun g => S.smul_o g) fun g q hg e =>
    S.eq_o (g := g) hfix ((mem_zpowers_of_prime_card card (g' := ⟨c, Subgroup.mem_zpowers c⟩) hg).imp fun _ e => congrArg Subtype.val e) e
  exact finPd_of_components χ (S.incl Y) (fun _ _ _ e => congrArg Prod.snd e) hY (S.dim_induced_simplicialSet Y u hY) _ (fun _ x => w x.1) (fun _ _ _ _ => rfl)
    (fun _ _ x => congrArg w ((congrArg (· • x.1) (map_one u)).trans (one_smul _ _))) (fun _ _ => w₀)
    fun _ x => (eq_or_ne x.1 S.o).imp (fun e => ⟨x.2, Prod.ext e.symm rfl⟩) (w₁ x.1)

end ArtinAllFields.GammaSpaceModel.Twist
