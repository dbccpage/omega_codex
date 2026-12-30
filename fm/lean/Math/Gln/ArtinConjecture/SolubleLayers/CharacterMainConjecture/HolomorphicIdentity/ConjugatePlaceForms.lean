import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalMultivector
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {O : Type} [CommRing O] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p} (G : Germ T F τ ψ O) (D : Pres T fr i)
open Loc Matrix
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

variable (ψ z) in
def HasEps : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] (s : J → Γ p), (∀ j, s j ∈ fr.typ i) → (∀ j l, (s j)⁻¹ * s l ∈ fr.H i → j = l) →
  ∀ e : Option J ⊕ Option (Fib fr i) ≃ Fin ((fr.H i).index + 2), ∃ (u : AddChar (GQ → ℤ) (𝕌 p)) (μ : Polynomial (boundedHolomorphicSubalgebra₂ K T)), μ.Monic ∧
    ∀ y : CritPt T ψ fr, ∃ γ δ, Root (atPt y.χ.1) μ δ ∧ y.Gam i γ ∧ ∀ (c : J → _) (Ω : J → _) (h : Fib fr i → _) (w : Γ p → Qp p),
      (∀ j, IsExpAt z (fr.H i) (fr.loc y.χ i) (s j) (c j) (Ω j)) → (∀ j, h j ∈ Z1 fr y.χ i) →
      ιC (γ * ∏ j, (y.k (toAbsoluteGalois p (B.dec 1 (s j) * fr.base i)) - 1).toNat.factorial / Ω j) *
        emb (of fun a b => Sum.elim (Option.elim' (fun g => (fr.loc y.χ i g).1 - 1) c) (Option.elim' w h) a (D.x (e b))).det =
      u y.k * δ * (∑ a, ev T ℤ_[p] y.χ.1 (D.r a) * emb (w (D.x a))) * y.star z h

theorem exists_list {J : Type} [Fintype J] {H Φ} {s : J → Γ p} (l : Lists H Φ s) : ∃ (I : Type) (_ : Fintype I) (s : I → Γ p), (∀ i, s i ∈ Φ) ∧
    (∀ i j, (s i)⁻¹ * s j ∈ H → i = j) ∧ (∀ t ∈ Φ, ∃ i, (s i)⁻¹ * t ∈ H) ∧ Fintype.card I + Fintype.card J = H.index := by
  have := H.quotient_finite_of_isOpen l.isOpen
  choose u a b using fun i : (QuotientGroup.mk '' Φ : Set (Γ p ⧸ H)) => i.2
  refine ⟨_, .ofFinite _, u, a, ?_⟩
  simp only [← QuotientGroup.eq, b, Fintype.card_eq_nat_card]
  refine ⟨fun _ _ => Subtype.ext, fun t h => ⟨⟨_, t, h, rfl⟩, rfl⟩, Nat.card_sum.symm.trans (Nat.card_eq_of_bijective (Sum.elim Subtype.val fun j => (s j : Γ p ⧸ H))
    ⟨Subtype.val_injective.sumElim (fun i j e => l.inj i j (QuotientGroup.eq.1 e)) fun i j e => l.off j ?_, QuotientGroup.mk_surjective.forall.2 fun t => ?_⟩)⟩
  · simpa using (l.stable _ _ (QuotientGroup.eq.1 ((b i).trans e))).2 (a i)
  by_cases h : t ∈ Φ
  · exact ⟨.inl ⟨_, t, h, rfl⟩, rfl⟩
  obtain ⟨j, g, m, rfl⟩ := l.surj t h
  exact ⟨.inr j, (QuotientGroup.mk_mul_of_mem _ m).symm⟩

theorem adj_span {I J κ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field κ] {P : Matrix (I ⊕ J) (I ⊕ J) κ} (d : P.det ≠ 0) (v) :
    (∀ j, P.adjugateᵀ (.inr j) ⬝ᵥ v = 0) ↔ v ∈ Submodule.span κ (.range fun i => P (.inl i)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun h => ?_, by rintro ⟨a, rfl⟩; simp [dotProduct_sum, adj_dot]⟩
  obtain ⟨a, rfl⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det P).2 d.isUnit) v
  simp [vecMul_eq_sum, dotProduct_sum, adj_dot, d] at h
  exact ⟨a ∘ .inl, by simp [vecMul_eq_sum, h]⟩

theorem Germ.complete {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (V : I → I ⊕ Option J → O) (r)
    (ind : LinearIndependent (Qp p) fun i => G.x ∘ V i) (h : ∀ i, V i ⬝ᵥ G.j ∘ r = 0) : ∃ P : Matrix (I ⊕ Option J) _ O, (∀ i, P (.inl i) = V i) ∧ (P.map G.x).det ≠ 0 ∧
      (G.x (P (.inr none) ⬝ᵥ G.j ∘ r) = 0 → ∀ k, evalAlgebraic T ψ (r k) = 0) ∧
      ((∀ k, evalAlgebraic T ψ (r k) = 0) → ∀ χ, G.val χ (P (.inr none) ⬝ᵥ G.j ∘ r) = 0 → ∀ k, evalAlgebraic T χ.1 (r k) = 0) := by
  obtain ⟨w, d, ne⟩ := exists_complete ind (r := G.x ∘ G.j ∘ r) fun i => by rw [← G.x.map_dotProduct, h, map_zero]
  obtain ⟨t, t0, ht⟩ : ∃ t : I ⊕ Option J → 𝕌 p, (∀ k, t k * emb (evalAlgebraic T ψ (r k)) = 0) ∧
      ((∀ k, evalAlgebraic T ψ (r k) = 0) → ∀ a (r : I ⊕ Option J → _), emb a + ∑ k, emb (r k) * t k = 0 → r = 0) := by
    by_cases z : ∀ k, evalAlgebraic T ψ (r k) = 0
    exacts [(exists_indep _ p).imp fun t h => ⟨by simp [z], fun _ => h⟩, ⟨0, by simp, (z · |>.elim)⟩]
  choose W W1 W2 using fun j k => G.lift (fun χ => emb (w j k) + t k * ev T ℤ_[p] χ (r k)) (add_mem (Subalgebra.algebraMap_mem _ (emb (w j k)))
    (Subalgebra.smul_mem _ (bounded_le_nice (fun _ => And.left) (toBoundedFunctions G.level (r k)).2) (t k))) (w j k) (by simp only [← emb_evalAlgebraic G.level G.self.1, t0, add_zero])
  refine ⟨of (Sum.elim V W), fun _ => rfl, (congrArg det (by ext (i | i) k; exacts [rfl, W1 ..])).trans_ne d, fun (z : G.x (W none ⬝ᵥ _) = 0) k => ?_,
    fun e χ (z : G.val χ (W none ⬝ᵥ _) = 0) k => ?_⟩
  · rw [G.x.map_dotProduct, show G.x ∘ W none = w none from funext (W1 _)] at z
    exact (G.xj _).symm.trans (congrFun (not_imp_not.1 ne z) k)
  refine mul_self_eq_zero.1 (congrFun (ht e (∑ k, w none k * evalAlgebraic T χ.1 (r k)) (fun k => evalAlgebraic T χ.1 (r k) * evalAlgebraic T χ.1 (r k)) (.trans ?_ z)) k)
  simp only [dotProduct, map_sum, ← Finset.sum_add_distrib, map_mul, W2, Function.comp, G.hj, emb_evalAlgebraic G.level χ.2.1]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 300000 in
theorem rows_bar (mix : fr.place i ∈ F.mix) (ht : (Typ.flip F τ).Good) (hK : (Typ.flip F τ).Over K) (hP : fr.place i ∉ above p (B.P false))
    (hyp : fr.Hyp (B.P false) ψ) (gen : ¬ P.HasBePeriod (fr.H i) (P.ofChar (fr.loc ψ i))) (eps : HasEps ψ z D) : ∃ c α β, IsRows z G D c α β := by
  have l := (lists fr i ht hK).2
  have ho := l.isOpen
  obtain ⟨J, _, s, s1, s2, s3, card⟩ := exists_list l
  have := Classical.decEq J
  have e : Option J ⊕ Option (Fib fr i) ≃ Fin ((fr.H i).index + 2) := Fintype.equivFinOfCardEq (by rw [← card, Fintype.card_sum, Fintype.card_option, Fintype.card_option]; ring)
  obtain ⟨u, μ, mon, eps⟩ := eps J s s1 s2 e
  choose n hn using fun j => (hyp i _).2 hP (s1 j)
  have w (j χ) (m : χ ∈ hyper T F τ ψ) : P.wt (fr.loc χ i) (s j) = n j + 1 := by
    rw [← hn, wt_frame G.fixed, wt_frame G.fixed, m.2 _ (.inr ((mem_embeddings_of_mem_typ fr i _).2 hP (s1 j)))]
  have ch := isChar fr ψ i
  choose c₀ Ω₀ h₀ using fun j => exists_isExpAt z B.odd ho ch (hn j)
  choose E sc msc xE c Ω t hc vE using fun j => exists_exp G mix (w j) (h₀ j)
  obtain ⟨vec, hvec⟩ : ∃ vec : (Γ p → Qp p) →ₗ[Qp p] _ → Qp p, ∀ h b, vec h b = h (D.x (e b)) := ⟨.funLeft _ _ fun b => D.x (e b), fun _ _ => rfl⟩
  have Z (χ : hyper T F τ ψ) := D.iff χ χ.2.1 (evalAlgebraic T χ.1) (emb_evalAlgebraic G.level χ.2.1)
  have dot {R : Type} [CommRing R] (f : O →+* R) (a : _ → O) (b) : f ∘ a ∘ e.symm ⬝ᵥ b = f ∘ a ⬝ᵥ b ∘ e := comp_equiv_symm_dotProduct (f ∘ a) b e
  have vec' (h : Γ p → Qp p) : (fun k => h (D.x k)) ∘ e = vec h := (funext (hvec h)).symm
  have rZ (χ : hyper T F τ ψ) {h} (m : h ∈ Z1 fr χ i) : emb ∘ vec h ⬝ᵥ G.val χ ∘ G.j ∘ D.r ∘ e = 0 := by
    rw [dotProduct_comm, ← map_zero emb, ← ((Z χ h).1 m).1, ← comp_equiv_dotProduct_comp_equiv _ _ e, vec', emb.map_dotProduct]
    exact congrArg (· ⬝ᵥ _) (funext fun _ => G.hj ..)
  let b (χ : ArtinSoluble.Z.Twist K) (g) := (fr.loc χ i g).1 - 1
  have bZ (χ) : b χ ∈ Z1 fr χ i := B1_le (isChar ..) cob_mem
  obtain ⟨V, xV, vV⟩ : ∃ V : Option J → _ → O, (∀ j, G.x ∘ V j = vec (Option.elim' (b ψ) c₀ j)) ∧ ∀ (χ : hyper T F τ ψ) j, G.val χ ∘ V j =
      Option.elim' (emb ∘ vec (b χ)) (fun j => (sc j χ / ιC (Ω j χ)) • emb ∘ vec (c j χ) + t j χ • emb ∘ vec (b χ)) j := by
    refine ⟨Option.elim' (fun k => G.j (Iwasawa.of _ (toCl _ T (inK _ (decAt B (fr.base i) (D.x (e k))))) - 1)) fun j k => E j (D.x (e k)), ?_, ?_⟩ <;> simp only [← vec']
    · exact Option.rec (funext fun k => (G.xj _).trans (by rw [map_sub, map_one, evalAlgebraic_of G.level G.self.1]; rfl)) fun j => funext fun _ => xE ..
    · exact fun χ => Option.rec (funext fun k => (G.hj ..).trans (by rw [map_sub, map_one, evalAlgebraic_of G.level χ.2.1]; rfl)) fun j => funext fun _ => vE ..
  have key {h} (m : h ∈ Z1 fr ψ i) (a : Option J → Qp p) : ∑ j, a j • G.x ∘ V j = vec h ↔
      ∀ g ∈ fr.H i, (h - ∑ j : J, a j • c₀ j) g = fr.loc ψ i g * a none - a none := by
    simp only [xV, ← map_smul, ← map_sum]
    have k (h) (m : h ∈ Z1 fr ψ i) : vec h = 0 ↔ ∀ g ∈ fr.H i, h g = 0 := ⟨fun z g hg => by
      rw [((Z ⟨ψ, G.self⟩ h).1 m).2 g hg, ← comp_equiv_dotProduct_comp_equiv _ _ e, vec', z, dotProduct_zero], fun z => funext fun k => (hvec ..).trans (z _ (D.x _).2)⟩
    rw [eq_comm, ← sub_eq_zero, ← map_sub, k _ (sub_mem m (sum_mem fun j _ => Submodule.smul_mem _ _ (by cases j; exacts [bZ ψ, (h₀ _).mem z B.odd ho ch])))]
    refine forall₂_congr fun g _ => .trans (Eq.congr_left ?_) sub_eq_zero
    simp [b]; ring
  have rV (j) : V j ⬝ᵥ G.j ∘ D.r ∘ e = 0 := G.zero _ fun χ => by
    rw [RingHom.map_dotProduct, vV]
    rcases j with _ | j
    exacts [rZ χ (bZ χ), by simp only [Option.elim', add_dotProduct, smul_dotProduct, rZ χ (bZ χ), rZ χ ((hc j χ).mem z B.odd ho (isChar ..)), smul_zero, add_zero]]
  obtain ⟨M, hM, d0, un, al⟩ := G.complete V (D.r ∘ e) (Fintype.linearIndependent_iff.2 fun a h => by
    replace h := (key (zero_mem _) a).1 (h.trans vec.map_zero.symm)
    rw [zero_sub] at h
    have a0 : ∀ j : J, a j = 0 := congrFun (exp_independent z B.odd ho ch s2 (gen ·.1) h₀ (a := fun j => a j) ((Submodule.neg_mem_iff _).1 ⟨a none, h⟩))
    refine Option.rec (by_contra fun ne => ?_) a0
    obtain ⟨j, -⟩ := s3 _ l.ne.some_mem
    refine Nat.cast_add_one_ne_zero _ ((hn j).symm.trans (P.wt_of_finOrder ho fun g hg => ?_))
    rw [show fr.loc ψ i g = 1 by simpa [a0, sub_eq_zero, ne] using (h g hg).symm]; exact .one) rV
  have rz {χ} (pt : IsPt T χ) : (∀ k, evalAlgebraic T χ ((D.r ∘ e) k) = 0) ↔ IsEps χ fr i := (e.forall_congr_right (q := fun k => evalAlgebraic T χ (D.r k) = 0)).trans (r_zero D G.level pt)
  have adj {R : Type} [CommRing R] (f : O →+* R) (j) : f ∘ M.adjugateᵀ j = (M.map f).adjugateᵀ j := congr($(f.map_adjugate M)ᵀ j)
  have span (v) : (∀ j, G.x ∘ M.adjugateᵀ (.inr j) ⬝ᵥ v = 0) ↔ v ∈ Submodule.span (Qp p) (.range fun i => G.x ∘ V i) := by
    simp only [adj, ← hM]; exact adj_span d0 v
  have rel : ∑ j, (M j ⬝ᵥ G.j ∘ D.r ∘ e) • M.adjugateᵀ j = M.det • G.j ∘ D.r ∘ e :=
    (vecMul_eq_sum (M *ᵥ _) _).symm.trans (by rw [vecMul_transpose, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec])
  simp only [Fintype.sum_sum_type, hM, rV, zero_smul, Finset.sum_const_zero, zero_add, Fintype.sum_option] at rel
  have xd : G.x M.det ≠ 0 := (G.x.map_det M).trans_ne d0
  refine ⟨fun j => M.adjugateᵀ (.inr j) ∘ e.symm, M (.inr none) ⬝ᵥ G.j ∘ D.r ∘ e, M.det, fun h m => ?_, fun j => ?_, mt fun z => (rz G.self.1).1 (un z),
    fun h => ⟨xd, ⟨fun j => M (.inr j) ⬝ᵥ G.j ∘ D.r ∘ e, funext fun k => by simpa using congrFun rel (e.symm k)⟩, fun χ z => (rz χ.2.1).1 (al ((rz G.self.1).2 h) χ z)⟩,
    _, mul_mem (prod_mem (t := .univ) fun j _ => const_mem ((map_ne_zero ιC).2 (Nat.cast_ne_zero.2 (n j).factorial_ne_zero))) (pow_mem (G.mem xd) (Fintype.card (Option J) + 1)),
    _, mul_mem (G.mem (a := M.adjugate.det) (by rw [det_adjugate, map_pow]; exact pow_ne_zero _ xd)) (prod_mem (t := .univ) fun j _ => msc j), u, μ, mon, fun y => ?_⟩
  · simp only [dot, vec']
    refine .trans ?_ ((span _).symm.trans ⟨fun h j _ => h j, fun k => Option.rec ?_ fun j => k _ nofun⟩)
    · rw [Frame.sub, if_neg hP]
      refine ⟨fun k => (Submodule.span_le (p := Submodule.comap vec (.span (Qp p) (.range fun j => G.x ∘ V j)))).2 ?_ k, fun k => ?_⟩
      · rintro h ⟨z', Ω', t, tt, ex⟩
        obtain ⟨Ω', ex⟩ := exp_indep z ex
        obtain ⟨j, hj⟩ := s3 t tt
        obtain ⟨a, -, -, u, hu⟩ := (((h₀ j).mul z B.odd ho ch hj).iff z B.odd ho ch (c' := h) (Ω' := Ω')).1 (by rwa [mul_inv_cancel_left])
        exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨Option.elim' u (Pi.single j (a * fr.loc ψ i ((s j)⁻¹ * t))),
          (key (ex.mem z B.odd ho ch) _).2 fun g m => .trans (by simp [Pi.single_apply, mul_assoc]) (hu g m)⟩
      obtain ⟨a, k⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 k
      obtain ⟨j, -⟩ := s3 _ l.ne.some_mem
      refine (Submodule.sub_mem_iff_left (y := ∑ j : J, a j • c₀ j) _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))).1
        ((Submodule.add_mem_iff_left (y := c₀ j) _ (Submodule.subset_span ?_)).1 (Submodule.subset_span ⟨z, Ω₀ j, _, s1 j, ?_⟩))
      iterate 2 exact ⟨z, _, _, s1 j, h₀ j⟩
      exact ((h₀ j).iff z B.odd ho ch).2 ⟨1, one_ne_zero, (one_mul (Ω₀ j)).symm, by rw [one_smul, add_sub_cancel_right]; exact ⟨_, (key m a).1 k⟩⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : (_ → O) →ₛₗ[G.x] Qp p, ∀ c, φ c = G.x ∘ c ⬝ᵥ vec h :=
      ⟨⟨⟨fun c => G.x ∘ c ⬝ᵥ vec h, by simp⟩, fun _ _ => by simp [-Fintype.sum_sum_type, dotProduct, Finset.mul_sum, mul_assoc]⟩, fun _ => rfl⟩
    have r0 : φ (G.j ∘ D.r ∘ e) = 0 := by
      rw [hφ, dotProduct_comm, ← map_eq_zero emb, emb.map_dotProduct, ← rZ ⟨ψ, G.self⟩ m]; exact congrArg _ (funext fun _ => G.hx _)
    have := congrArg φ rel
    simp only [map_add, map_sum, map_smulₛₗ, r0, fun j => (hφ _).trans (k (some j) nofun), smul_zero, Finset.sum_const_zero, add_zero, smul_eq_zero] at this
    exact this.elim (fun z => k _ fun _ => (rz G.self.1).1 (un z)) (hφ _).symm.trans
  · rw [dot, vec' (b ψ)]; exact (span _).2 (Submodule.subset_span ⟨none, xV _⟩) j
  obtain ⟨γ, δ, root, gam, H⟩ := eps y
  refine ⟨γ, δ, root, gam, fun h m => ?_⟩
  have fac (j) : (y.k (toAbsoluteGalois p (B.dec 1 (s j) * fr.base i)) - 1).toNat = n j := by rw [y.wt G.fixed (n := n j + 1) (by simpa using w j _ y.χ.2)]; simp
  simp only [fac] at H
  have R := det_rescale (b := emb ∘ vec (b y.χ)) (c := fun j => emb ∘ vec (c j y.χ)) (h := fun l => emb ∘ vec (h l)) (r := G.val y.χ ∘ G.j ∘ D.r ∘ e)
    (x := ιC (γ * ∏ j, (n j).factorial / Ω j y.χ)) (y := u y.k * δ * y.star z h) (fun k => by
      obtain ⟨w, hw⟩ : ∃ w : Γ p → Qp p, ∀ l, emb (w (D.x l)) = if l = e k then 1 else 0 :=
        ⟨fun g => evalAlgebraic T ψ (D.u g (e k)), fun l => by simp [D.u_x, Pi.single_apply, eq_comm (a := l)]⟩
      refine .trans (congrArg _ ?_) ((H _ _ h w (hc · y.χ) m).trans ?_)
      · rw [emb.map_det]; refine congrArg det ?_; ext ((_ | j) | _ | j) l <;> simp [hvec, b, hw, Pi.single_apply]
      · simp only [hw, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', Function.comp, G.hj, emb_evalAlgebraic G.level y.χ.2.1]; ring)
    (fun j => sc j y.χ / ιC (Ω j y.χ)) (t · y.χ) (G.val y.χ ∘ M (.inr none))
  rw [← funext (vV y.χ), ← RingHom.map_dotProduct] at R
  generalize hN : of (Sum.elim _ (Option.elim' (G.val y.χ ∘ M (.inr none)) _)) = N at R
  have A : G.val y.χ M.det ^ (Fintype.card (Option J) + 1) * (of fun j l : Fib fr i => G.val y.χ ∘ M.adjugateᵀ (.inr j) ∘ e.symm ⬝ᵥ fun k => emb (h l (D.x k))).det =
      G.val y.χ M.adjugate.det * N.det := by
    subst hN
    simp only [RingHom.map_det, RingHom.map_adjugate, dot, adj, ← vec']
    exact det_adj (P := M.map (G.val y.χ)) (N := of (Sum.elim (fun j => G.val y.χ ∘ V j) (Option.elim' _ fun l k => emb (h l (D.x (e k))))))
      (fun j => congrArg (G.val y.χ ∘ ·) (hM j).symm) rfl
  have Ω0 : ∏ j, ιC (Ω j y.χ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by obtain ⟨_, _, _, _, -, -, -, -, n, -⟩ := hc j y.χ; exact (map_ne_zero _).2 n
  simp only [map_mul, map_prod, map_div₀, Finset.prod_div_distrib, mul_div, div_mul_eq_mul_div, div_left_inj' Ω0] at R
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
  linear_combination G.val y.χ M.adjugate.det * R + ιC γ * (∏ j, ιC (n j).factorial) * A

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
