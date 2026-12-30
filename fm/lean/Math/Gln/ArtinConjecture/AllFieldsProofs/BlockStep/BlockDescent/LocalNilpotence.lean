import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.TotalConeMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory CategoryTheory.Limits ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A] {r : ℕ} {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

theorem n0_mid {X₁ X₂ X₃ : ℤ → Type*} [∀ n, AddCommGroup (X₁ n)] [∀ n, AddCommGroup (X₂ n)] [∀ n, AddCommGroup (X₃ n)]
    {S : Side X₁ X₂ X₃} (h : S.Ok) (n : ℤ) (n₁ : ∀ x, IsKilledByPower (S.e₁ n) x) (n₃ : ∀ x, IsKilledByPower (S.e₃ n) x) : ∀ x, IsKilledByPower (S.e₂ n) x := fun y => by
  obtain ⟨k, hk⟩ := n₃ (S.g n y)
  rw [← Inter.pow (h.ge n)] at hk
  obtain ⟨x, hx⟩ := h.ex₂ n _ hk
  obtain ⟨m, hm⟩ := n₁ x
  refine ⟨m + k, ?_⟩
  rw [pow_add, end_mul_apply, ← hx, ← Inter.pow (h.fe n), hm, map_zero]

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) (j : ℕ)

abbrev zXModPow (V : 𝒞) : AdditiveChainMapModIdeal (Y.X.obj V) (Y.X.obj V) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom (Y.zX.app V) _

def IsLocallyNilpotentOnCohomology (V : 𝒞) (n : ℤ) : Prop := ∀ x : H (Y.X.obj V) (Ideal.span {Y.ϖ} ^ j) n, N0 ((Y.zXModPow j V).eH n) x

theorem locallyNilpotent_of_epsilon_eq_zero (hε : Y.ε = 0) {V : 𝒞} {n : ℤ} (G : Y.G h j V n) : ∀ c, N0 ((Y.zA h j V).eH n) c := by
  intro c
  obtain ⟨c1, h1, h0⟩ := decomp (G.1 c)
  have hz : ∀ v, (Y.εA h j V).eH n v = 0 := by
    intro v
    obtain ⟨y, hy, rfl⟩ := cls_surj v
    show (Y.εA h j V).H n (cls y hy) = 0
    rw [AdditiveChainMapModIdeal.H_cls, cls_eq_zero]
    convert Submodule.zero_mem _ using 1
    funext J m
    show Y.ε V J m.1 (y J m) = 0
    rw [hε]; rfl
  have : c1 = 0 := G.2.2.2 c1 h1 (isKilledByPower_of_apply_eq_zero (hz _))
  rw [this, sub_zero] at h0; exact h0

theorem col_surj (V : 𝒞) (sp : IsSplit (Y.incl.app V) (Y.proj.app V)) {n : ℤ} (u : (Y.X.obj V).X n)
    (hu : u ∈ cyc (Y.X.obj V) (Ideal.span {Y.ϖ} ^ j) n) :
    ∃ c : ConeTerm₂ (Y.B.obj V) (Y.W.obj V) n, c ∈ cyc (Y.ConeFunctor.obj V) (Ideal.span {Y.ϖ} ^ j) n ∧ ((Y.proj.app V).f n).hom c.2 = u := by
  obtain ⟨-, σ, -, hσ, -⟩ := split_ap _ _ sp n
  obtain ⟨ρ₁, σ₁, -, -, h₃⟩ := split_ap _ _ sp (n + 1)
  obtain ⟨ρ₂, -, hρ₂, -, -⟩ := split_ap _ _ sp (n + 1 + 1)
  set w := σ u
  have hdw : ((Y.proj.app V).f (n + 1)).hom ((Y.W.obj V).d n (n + 1) |>.hom w) ∈ (Ideal.span {Y.ϖ} ^ j) • (⊤ : Submodule A ((Y.X.obj V).X (n + 1))) := by
    rw [← comm_ap, hσ]; exact hu
  refine ⟨(sx (-ρ₁ (((Y.W.obj V).d n (n + 1)).hom w)), w), ?_, hσ u⟩
  refine (cone_cyc Y.ϖ j (Y.incl.app V) _).2 ⟨?_, ?_⟩
  · show ((Y.B.obj V).d (n + 1) (n + 1 + 1)).hom (-ρ₁ (((Y.W.obj V).d n (n + 1)).hom w)) ∈ _
    rw [← hρ₂ ((Y.B.obj V).d (n + 1) (n + 1 + 1) |>.hom _), ← comm_ap]
    apply lin_mem
    have e : ((Y.incl.app V).f (n + 1)).hom (-ρ₁ (((Y.W.obj V).d n (n + 1)).hom w)) =
        σ₁ (((Y.proj.app V).f (n + 1)).hom (((Y.W.obj V).d n (n + 1)).hom w)) - ((Y.W.obj V).d n (n + 1)).hom w := by
      rw [map_neg, eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add]; exact (h₃ _).symm.trans (add_comm _ _)
    rw [e, map_sub, d_d_apply_eq_zero, sub_zero]
    exact d_mem _ (lin_mem _ hdw)
  · show ((Y.W.obj V).d n (n + 1)).hom w + ((Y.incl.app V).f (n + 1)).hom (-ρ₁ (((Y.W.obj V).d n (n + 1)).hom w)) ∈ _
    rw [map_neg, ← sub_eq_add_neg]
    have := h₃ (((Y.W.obj V).d n (n + 1)).hom w)
    rw [show ((Y.W.obj V).d n (n + 1)).hom w - ((Y.incl.app V).f (n + 1)).hom (ρ₁ (((Y.W.obj V).d n (n + 1)).hom w)) =
      σ₁ (((Y.proj.app V).f (n + 1)).hom (((Y.W.obj V).d n (n + 1)).hom w)) by rw [sub_eq_iff_eq_add]; exact this.symm.trans (add_comm _ _)]
    exact lin_mem _ hdw
end FunctorialDescentData

namespace FunctorialDescentData
variable (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) (j : ℕ)

theorem isLocallyNilpotentOnCohomology_of_isSplit (hε : Y.ε = 0) (V : 𝒞) (sp : IsSplit (Y.incl.app V) (Y.proj.app V)) (n : ℤ) (G : Y.G h j V n) : Y.IsLocallyNilpotentOnCohomology j V n := by
  intro x
  obtain ⟨u, hu, rfl⟩ := cls_surj x
  obtain ⟨c, hc, hcu⟩ := Y.col_surj j V sp u hu
  let κA : AdditiveChainMapModIdeal (Y.ConeFunctor.obj V) (Y.X.obj V) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
    AdditiveChainMapModIdeal.ofHom (κ (Y.incl.app V) (Y.proj.app V) sp.1) (Ideal.span {Y.ϖ} ^ j)
  let c' : (Y.ConeFunctor.obj V).X n := c
  have e : cls (M := Y.X.obj V) (𝔟 := Ideal.span {Y.ϖ} ^ j) u hu = κA.H n (cls (M := Y.ConeFunctor.obj V) c' hc) :=
    ((AdditiveChainMapModIdeal.H_cls κA hc).trans (cls_congr _ hcu)).symm
  rw [e]
  exact (Y.locallyNilpotent_of_epsilon_eq_zero h j hε G _).map (fun c'' => AdditiveChainMapModIdeal.H_comm (Y.zA h j V) (Y.zXModPow j V) κA κA
    (fun n y => (congr((($(NatTrans.congr_app h.z_proj V)).f n).hom y.2))) n c'')

theorem isLocallyNilpotentOnCohomology_of_iso {X X' : 𝒞} (f : X ⟶ X') (g : X' ⟶ X) (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 X') (n : ℤ)
    (hN : Y.IsLocallyNilpotentOnCohomology j X' n) : Y.IsLocallyNilpotentOnCohomology j X n := by
  have e1 : ∀ (m : ℤ) (x : (Y.X.obj X).X m), ((Y.X.map g).f m).hom (((Y.X.map f).f m).hom x) = x := fun m x => by
    have := congr(((Y.X.map $hfg).f m).hom x); simpa using this
  have e2 : ∀ (m : ℤ) (x : (Y.X.obj X').X m), ((Y.X.map f).f m).hom (((Y.X.map g).f m).hom x) = x := fun m x => by
    have := congr(((Y.X.map $hgf).f m).hom x); simpa using this
  have b := H_bij (AdditiveChainMapModIdeal.ofHom (Y.X.map g) (Ideal.span {Y.ϖ} ^ j)) (fun m y => ⟨_, e1 m y⟩)
    (fun m x hx => by rw [← e2 m x]; exact lin_mem _ hx) n
  intro x
  obtain ⟨x', rfl⟩ := b.2 x
  refine (hN x').map (fun c => ?_)
  exact AdditiveChainMapModIdeal.H_comm (Y.zXModPow j X') (Y.zXModPow j X) _ _ (fun n y => (congr(((($(Y.zX.naturality g)).f n).hom y))).symm) n c

abbrev zXTotalModPow (π : CochainComplex 𝒞 ℤ) : AdditiveChainMapModIdeal ((tot Y.X).obj π) ((tot Y.X).obj π) (Ideal.span {Y.ϖ} ^ j) (Ideal.span {Y.ϖ} ^ j) :=
  AdditiveChainMapModIdeal.ofHom ((totMap Y.zX).app π) _

def IsLocallyNilpotentOnTotal (π : CochainComplex 𝒞 ℤ) (n : ℤ) : Prop := ∀ x : H ((tot Y.X).obj π) (Ideal.span {Y.ϖ} ^ j) n, N0 ((Y.zXTotalModPow j π).eH n) x

theorem XT_of_isZero_ne {V : CochainComplex 𝒞 ℤ} {a : ℤ} (hz : ∀ i ≠ a, IsZero (V.X i)) (Xc : ∀ m, Y.IsLocallyNilpotentOnCohomology j (V.X a) m) (n : ℤ) :
    Y.IsLocallyNilpotentOnTotal j V n := by
  have hn : a + (n - a) = n := by ring
  intro x
  obtain ⟨x', rfl⟩ := (columnToTotalCohomology_bijective (Φ := Y.X) hz (Ideal.span {Y.ϖ} ^ j) hn).2 x
  refine (Xc (n - a) x').map (fun c => ?_)
  obtain ⟨y, hy, rfl⟩ := cls_surj c
  show (columnToTotalCohomology (Φ := Y.X) hz _ hn) ((Y.zXModPow j (V.X a)).H _ (cls y hy)) = (Y.zXTotalModPow j V).H n ((columnToTotalCohomology (Φ := Y.X) hz _ hn) (cls y hy))
  rw [AdditiveChainMapModIdeal.H_cls, columnToTotalCohomology_cls, columnToTotalCohomology_cls, AdditiveChainMapModIdeal.H_cls]
  exact cls_congr _ (totMap_of Y.zX y).symm

theorem XT_of_bounded (m : ℕ) : ∀ (lo : ℤ) (V : CochainComplex 𝒞 ℤ),
    (∀ i, i < lo ∨ lo + m ≤ i → IsZero (V.X i)) → (∀ a n, Y.IsLocallyNilpotentOnCohomology j (V.X a) n) → ∀ n, Y.IsLocallyNilpotentOnTotal j V n := by
  induction m with
  | zero =>
    intro lo V z _ n x
    have : Subsingleton (H ((tot Y.X).obj V) (Ideal.span {Y.ϖ} ^ j) n) :=
      H_subsingleton (ModuleCat.isZero_iff_subsingleton.1 (isZero_tot fun a _ _ => Tot.isZero_obj (z a (by omega))))
    rw [Subsingleton.elim x 0]; exact IsKilledByPower.zero _
  | succ m ih =>
    intro lo V z Xc
    obtain ⟨V', -, ι', ρ, a₁, a₂, a₃, a₄, -⟩ := Tot.exists_part (z (lo - 1) (by omega)) (lo < ·) (𝟙 V)
    obtain ⟨V'', -, σ, q, b₁, b₂, b₃, b₄, -⟩ := Tot.exists_part (z (lo - 1) (by omega)) (¬ lo < ·) (𝟙 V)
    simp only [not_not] at b₃
    let f : V' ⟶ V := ⟨ι', fun a b (e : a + 1 = b) => by
      by_cases k : lo < a
      · simp [a₄, a₂ b (by omega)]
      · simp [a₄, a₃ a k]⟩
    let g : V ⟶ V'' := ⟨q, fun a b (e : a + 1 = b) => by
      by_cases k : lo < b
      · simp [b₄, b₃ b k]
      · simp [b₄, reassoc_of% b₂ a (by omega)]⟩
    have all (a) : (f ≫ g).f a = 0 ∧ ρ a ≫ ι' a + q a ≫ σ a = 𝟙 _ := by
      by_cases k : lo < a
      · simp [f, g, a₂ a k, b₃ a k]
      · simp [f, g, a₃ a k, b₂ a k]
    have fg : f ≫ g = 0 := HomologicalComplex.hom_ext _ _ fun a => (all a).1
    have spl : ∀ a, ∃ r s, f.f a ≫ r = 𝟙 _ ∧ s ≫ g.f a = 𝟙 _ ∧ r ≫ f.f a + g.f a ≫ s = 𝟙 _ :=
      fun a => ⟨ρ a, σ a, a₁ a, b₁ a, (all a).2⟩
    have z' : ∀ i, i < lo + 1 ∨ lo + 1 + m ≤ i → IsZero (V'.X i) := fun a k => by
      rw [IsZero.iff_id_eq_zero, ← a₁]
      rcases k with k | k
      · simp [a₃ a (by omega)]
      · simp [(z a (by omega)).eq_of_tgt (ι' a) 0]
    have z'' : ∀ i ≠ lo, IsZero (V''.X i) := fun a k => by
      rw [IsZero.iff_id_eq_zero, ← b₁]
      by_cases k' : lo < a
      · simp [b₃ a k']
      · simp [(z a (by omega)).eq_of_tgt (σ a) 0]
    have X' : ∀ a n, Y.IsLocallyNilpotentOnCohomology j (V'.X a) n := fun a n => by
      by_cases k : lo < a
      · exact Y.isLocallyNilpotentOnCohomology_of_iso j (ι' a) (ρ a) (a₁ a) (a₂ a k) n (Xc a n)
      · intro x
        have : Subsingleton (H (Y.X.obj (V'.X a)) (Ideal.span {Y.ϖ} ^ j) n) := H_subsingleton (ModuleCat.isZero_iff_subsingleton.1
          ((HomologicalComplex.eval _ _ n).map_isZero (Y.X.map_isZero ((IsZero.iff_id_eq_zero _).2
            (by rw [← a₁ a, (a₃ a k).1, Limits.zero_comp])))))
        rw [Subsingleton.elim x 0]; exact IsKilledByPower.zero _
    have X'' : ∀ n, Y.IsLocallyNilpotentOnCohomology j (V''.X lo) n := fun n => Y.isLocallyNilpotentOnCohomology_of_iso j (σ lo) (q lo) (b₁ lo) (b₂ lo (lt_irrefl lo)) n (Xc lo n)
    have IH := ih (lo + 1) V' z' X'
    have S := Y.XT_of_isZero_ne j z'' X''
    have sX := isShortExactModIdeal_split (isSplit_tot Y.X fg spl) (Ideal.span {Y.ϖ} ^ j)
    let eX : ShortExactHom (AdditiveChainMapModIdeal.ofHom ((tot Y.X).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.X).map g) (Ideal.span {Y.ϖ} ^ j))
        (AdditiveChainMapModIdeal.ofHom ((tot Y.X).map f) (Ideal.span {Y.ϖ} ^ j)) (AdditiveChainMapModIdeal.ofHom ((tot Y.X).map g) (Ideal.span {Y.ϖ} ^ j)) :=
      ⟨Y.zXTotalModPow j V', Y.zXTotalModPow j V, Y.zXTotalModPow j V'', fun n x => congr(((($((totMap Y.zX).naturality f)).f n).hom x)),
        fun n x => congr(((($((totMap Y.zX).naturality g)).f n).hom x))⟩
    exact fun n => n0_mid (side_valid sX eX) n (IH n) (S n)

theorem nilOn_all {π : CochainComplex 𝒞 ℤ} (XT : ∀ j, 1 ≤ j → ∀ n, Y.IsLocallyNilpotentOnTotal j π n) :
    ArtinAllFields.EF.BlockStep₂.NilOn (Ideal.span {Y.ϖ}) (𝟙 _) ((totMap Y.zX).app π) := by
  intro j i x hx
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨0, Submodule.mem_sup_right ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  obtain ⟨k, hk⟩ := XT j hj i (cls x hx)
  obtain ⟨hc, e⟩ := AdditiveChainMapModIdeal.H_pow _ i (Y.zXTotalModPow j π) k hx
  rw [e, cls_eq_zero] at hk
  refine ⟨k, ?_⟩
  rw [end_pow_f _ (Ideal.span {Y.ϖ} ^ j)]
  exact hk
end FunctorialDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
