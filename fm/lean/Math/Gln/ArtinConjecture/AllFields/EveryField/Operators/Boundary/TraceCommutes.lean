import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LocalTrace
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.TraceCommutes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx Lc Md Swap
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {H : Hyp n n' R X S b} {χ : Kˣ →* R}
namespace TraceCommutes

abbrev sl (h : Pt (n + n') (n + n') K → W) (y : Mat K (n + n') (n + n')) (a : GA K (n + n')) : W := h (a, y)

theorem mv_inv {y} (h : y ∈ triInv n n' X b S') (γ δ : par (endSub n n' K b)) : X.mvMat (γ.1, δ.1) y ∈ triInv n n' X b S' := by
  have mul {x y} (a : x ∈ tri n n' X b) (c : y ∈ tri n n' X b) : x * y ∈ tri n n' X b := fun v m z k => by
    rw [Matrix.map_mul, ← mulVec_mulVec]; exact a v m _ (c v m z k)
  obtain ⟨t, x, e⟩ := h
  refine ⟨mul (mul (val_mem_tri.2 (emb_mem δ)) t) (val_mem_tri.2 (inv_mem (emb_mem γ))), X.emb δ.1 * x * (X.emb γ.1)⁻¹, ?_⟩
  have := congrArg (X.mvMat (γ.1, δ.1)) e
  simp only [Side.mvMat, Matrix.mul_smul, Matrix.smul_mul] at this; exact this

theorem mv_cancel (γ : GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n')) (y) : X.mvMat γ (X.mvMat γ⁻¹ y) = y := by
  simp [Side.mvMat, mul_assoc, -coe_units_inv]

variable (X b S' χ) in
abbrev tot (Ψ : ParabolicSystem n n' K R b W) := within (parabolicCorrespondence X b S' χ Ψ) (vanish R W {z : Pt (n + n') (n + n') K | z.2 ∉ triInv n n' X b S'})

variable {Ψ : ParabolicSystem n n' K R b W} {r : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))}

theorem tot_cases {h} (m : h ∈ (tot X b S' χ Ψ).sub r) : h = 0 ∨ Shares (r.map pairUp) (endSub n n' K b, endSub n n' K b) ∧
    ∃ G : _ → Ψ.sub [], IsSch (invOn _ S') G ∧ ∀ y ∈ tri n n' X b, (G y).1 = sl h y := by
  have k : h ∈ ite _ _ (⊥ : Submodule R _) := m.1
  split_ifs at k with s
  swap; exact .inl k
  obtain ⟨g, t, rfl⟩ := k
  obtain ⟨a, c⟩ := Tr.mem_testsOn_iff_isSch.1 t
  exact .inr ⟨s, fun y => ⟨_, c y⟩, a.of_le (.desc _ Subtype.val a.smooth Subtype.val_injective) fun _ e => Subtype.ext e,
    fun y m => funext fun a => (Set.indicator_of_mem (s := {z : Pt _ _ K | z.2 ∈ tri n n' X b}) (a := (a, y)) m g).symm⟩

theorem sl_zero {h y} (m : h ∈ (tot X b S' χ Ψ).sub r) (k : y ∉ triInv n n' X b S') : sl h y = 0 := funext fun a => m.2 (a, y) k

theorem sl_mem {h} (m : h ∈ (tot X b S' χ Ψ).sub r) (y) : sl h y ∈ Ψ.sub [] := by
  by_cases k : y ∈ triInv n n' X b S'
  · obtain rfl | ⟨-, G, -, e⟩ := tot_cases m
    exacts [zero_mem _, e y k.1 ▸ (G y).2]
  · rw [sl_zero m k]; exact zero_mem _

theorem isPull_tot {α good mv} {la : _ → R} (P : (parFib n n' K b).IsPull α good Ψ (parabolicCorrespondence X b S' χ Ψ) mv (parKer X b S' la) (X.zetaLattice S' (cong p K _))) :
    (parFib n n' K b).IsPull α good Ψ (tot X b S' χ Ψ) mv (parKer X b S' la) (X.zetaLattice S' (cong p K _)) := by
  refine { P with valid := valid_within P.valid fun γ h m z k => ?_, sub := fun s f m a r x y z => ⟨P.sub s f m a r x y z, fun z k => ?_⟩ }
  · exact smul_eq_zero_of_right _ (m _ fun t => k (by have := mv_inv t γ.1 γ.2; rwa [Side.mv, mv_cancel] at this))
  refine Set.indicator_apply_eq_zero.2 fun _ => Set.indicator_apply_eq_zero.2 fun t => finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => ?_
  exact k ⟨t, x.out * z.1⁻¹, by rw [Units.val_mul, ← Matrix.smul_mul, e, Matrix.smul_mul, Units.mul_inv_cancel_right]⟩

def app {V : Type} (τ : Mat K (n + n') (n + n') → V → (GA K (n + n') → W) → GA K (n + n') → W) (s : V) (h : Pt (n + n') (n + n') K → W)
    (z : Pt (n + n') (n + n') K) : W := τ z.2 s (sl h z.2) z.1

def side (v : (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n')) × Bool) : GeneralLinearOver K (n + n') ⊕ GeneralLinearOver K (n + n') := cond v.2 (.inr v.1.2.g) (.inl v.1.1.g)

variable {τ₀ τ} (T : IsTwo b H χ S' τ₀ τ)
include T

theorem app_zero (s) : app τ s 0 = 0 := funext fun z => congrFun (T.lin z.2 s).zero z.1

variable (fin : S'.Finite)
include fin

theorem app_mem {h} (m : h ∈ (tot X b S' χ (FaceEndSystem H)).sub r) (s) : app τ s h ∈ (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')).sub r := by
  obtain rfl | ⟨sh, G, hG, e⟩ := tot_cases m
  · rw [app_zero T]; exact zero_mem _
  have sc : IsSch (Subtype.val ⁻¹' invOn _ S') fun y : tri n n' X b => sl h y.1 := by
    convert (hG.precomp (isClosed_tri (X := X) (b := b)).isClosedEmbedding_subtypeVal).comp Subtype.val rfl using 1
    all_goals first | rfl | exact funext fun y => (e y y.2).symm
  have : IsSch (Subtype.val ⁻¹' invOn _ S') fun y : tri n n' X b => τ y s (sl h y.1) := sc.of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    by_cases z : sl h y.1 = 0
    · filter_upwards [sc.smooth.eventually_eq y] with x a
      rw [a, z, (T.lin _ s).zero, (T.lin _ s).zero]
    have := (eventually_nhds_subtype_iff _ _ fun x => τ x s (sl h y.1) = τ y s (sl h y.1)).1
      ((T.smooth s _ (sl_mem m y.1)).eventually_eq ⟨y.1, by_contra fun k => z (sl_zero m k)⟩)
    filter_upwards [sc.smooth.eventually_eq y, (continuous_subtype_val.tendsto y).eventually (eventually_nhdsWithin_iff.1 this)] with x a c
    rw [a]; exact c (by_contra fun k => z (a ▸ sl_zero m k))) fun y z => by rw [z, (T.lin _ s).zero]
  obtain ⟨g, a, c, e⟩ := exists_extend (Tr.isOpen_invOn fin) this (M := (H.FaceMiddleSystem S').sub []) fun y => by
    by_cases k : y.1 ∈ triInv n n' X b S'
    · exact T.mem _ k s _ (sl_mem m _)
    · rw [sl_zero m k, (T.lin _ s).zero]; exact zero_mem _
  rw [show (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')).sub r = _ from if_pos sh]
  refine ⟨fun z => g z.2 z.1, Tr.mem_testsOn_iff_isSch.2 ⟨a, c⟩, funext fun z => (Set.indicator_apply {z : Pt _ _ K | z.2 ∈ tri n n' X b} (fun z => g z.2 z.1) z).trans ?_⟩
  split_ifs with k
  · exact congrFun (e ⟨z.2, k⟩) z.1
  · rw [app, sl_zero m fun x => k x.1, (T.lin _ s).zero]; rfl

theorem app_cocycle : (dbl (tot X b S' χ (FaceEndSystem H))).IsCocycle (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')) id (id ∘ Prod.fst) (deg K * (n * n')) fun r => app τ (r.map side) := by
  refine ⟨⟨fun _ _ => rfl, fun t _ => ⟨fun h m h' m' => funext fun z => ?_, fun c h m => funext fun z => ?_⟩, fun γ t _ h m => funext fun z => ?_,
    fun s t _ _ h m => app_mem T fin m _, fun s t l e h m nu y hy => ?_⟩, fun s t _ _ h m => ?_⟩
  · exact congrFun ((T.lin _ _).add _ (sl_mem m z.2) _ (sl_mem m' z.2)) z.1
  · exact congrFun ((T.lin _ _).smul c _ (sl_mem m z.2)) z.1
  · obtain ⟨y, hy⟩ : ∃ y, X.mvMat (γ.1.1, γ.2.1)⁻¹ z.2 = y := ⟨_, rfl⟩
    have a : sl ((dbl (tot X b S' χ (FaceEndSystem H))).ρ γ h) z.2 = (FaceEndSystem H).ρ γ.1 ((X.zetaShape _ S' S' χ).fac (γ.1.1, γ.2.1) • sl h y) := by rw [← hy]; rfl
    have c : (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')).ρ (id γ) (app τ (t.map side) h) z =
        (H.FaceMiddleSystem S').ρ γ.1 ((X.zetaShape _ S' S' χ).fac (γ.1.1, γ.2.1) • τ y (t.map side) (sl h y)) z.1 := by rw [← hy]; rfl
    rw [c, app, a, ← (T.lin _ _).smul _ _ (sl_mem m y)]
    by_cases k : y ∈ triInv n n' X b S'
    · rw [← T.eqv y k γ.1 γ.2 _ _ (Submodule.smul_mem _ _ (sl_mem m y)), ← hy, mv_cancel, List.map_map, List.map_map]
      refine congrArg (fun φ => τ z.2 (t.map φ) _ z.1) (funext ?_)
      rintro ⟨v, _ | _⟩ <;> rfl
    · rw [sl_zero m k, smul_zero, (T.lin _ _).zero]; exact congrFun (T.lin _ _).zero _
  · show τ y _ (sl h y) ∈ _
    by_cases z : sl h y = 0
    · rw [z, (T.lin _ _).zero]; exact zero_mem _
    obtain rfl | ⟨sh, -⟩ := tot_cases m
    · exact (z rfl).elim
    have sh' : Shares ((s.map Prod.fst).map forget) (endSub n n' K b) := List.forall_mem_map.2 fun v k => ⟨_, (sh _ (List.mem_map_of_mem k)).1, rfl⟩
    refine T.null y (by_contra fun k => z (sl_zero m k)) _ ((s.map Prod.fst).map forget) (fun o => ?_) _ ?_ (nu y hy)
    · simp only [List.map_eq_nil_iff] at o; simp [List.subset_nil.1 (o ▸ l)] at e
    rw [show (FaceEndSystem H).sub ((s.map Prod.fst).map forget) = (FaceEndSystem H).sub [] from (if_pos sh').trans (if_pos (by simp [Shares])).symm]
    exact sl_mem m y
  · suffices k : cob (fun r => app τ (r.map side) h) t = 0 by rw [k]; exact zero_mem _
    ext z
    rw [← ArtinSoluble.Z.K.cob_map side (app τ · h), ArtinSoluble.Z.K.cob_apply]
    by_cases k : z.2 ∈ triInv n n' X b S'
    · exact (ArtinSoluble.Z.K.cob_apply (τ z.2 · (sl h z.2)) _ z.1).symm.trans (congrFun (T.closed _ k _ _ (sl_mem m _)) _)
    · simp [app, sl_zero m k, (T.lin _ _).zero]

variable {c : Ker (n + n') (n + n') K R} (hc : (zetaSite _ X S' χ).IsCocycle (dimX K (n + n')) c) {la : (Af K)ˣ → R} (hl : IsTwFn S' χ la)
include hc hl

theorem commute {α good mv} (hf : (parFib n n' K b).IsFam (dimX K (n + n')) α good (parFund n n' X b))
    (P : (parFib n n' K b).IsPull α good (FaceEndSystem H) (parabolicCorrespondence X b S' χ (FaceEndSystem H)) mv (parKer X b S' la) (X.zetaLattice S' (cong p K _)))
    (P' : (parFib n n' K b).IsPull α good (H.FaceMiddleSystem S') (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')) mv (parKer X b S' la) (X.zetaLattice S' (cong p K _)))
    (C : (parabolicCorrespondence X b S' χ (FaceEndSystem H)).IsCocycle (FaceEndSystem H) Prod.fst forget (dimX K (n + n')) (parPush X b S' c))
    (C' : (parabolicCorrespondence X b S' χ (H.FaceMiddleSystem S')).IsCocycle (H.FaceMiddleSystem S') Prod.fst forget (dimX K (n + n')) (parPush X b S' c)) :
    Htpy R (-(deg K * (n * n') : ℕ)) (toMid b H S' ∘ parZeta X S' b c la _) (parZeta X S' b c la _ ∘ toMid b H S') := by
  refine transfer_comm (κ := parPush X b S' c) (T := fun s => app τ ((s.map Vx.g).map .inr)) (isPull_tot P) hf P' (cocycle_within _ C) C' T.cocycle (app_cocycle T fin)
    (mul_ne_zero Fintype.card_ne_zero (NeZero.ne _)) ((X.even_deg.mul_right _).mul_left _) T.htpy (fun r => ?_) (fun s t l r e h m => ?_) fun s f m u v t k => ?_
  · simp only [List.map_map]; rfl
  · rw [show (r.map (·, false)).map side = ((r.map forget).map Vx.g).map .inl by simp only [List.map_map]; rfl]
    generalize (r.map forget).map Vx.g = u
    have li := T.left 0 u ▸ T.lin 0 (u.map .inl)
    obtain rfl | ⟨sh, G, hG, eq⟩ := tot_cases m
    · rw [app_zero T, (C.lin t e).zero, li.zero]
    have di := hc.dist (t.map pairUp) trivial
    have key (L : (FaceEndSystem H).sub [] →ₗ[R] GA K (n + n') → H.W) (h) (e : ∀ y ∈ tri n n' X b, L (G y) = sl h y) : parPush X b S' c t h = L (integ (c (t.map pairUp)) G) :=
      funext fun a => (integ_onClosed di (fun U k d => hc.supp _ U trivial k (d.mono_right fun y hy => hy _ fun v m => sh v (List.map_subset _ l m)))
        (hG.comp (L · a) (by simp)) fun y m => congrFun (e y m) a).trans (integ_map di hG (LinearMap.proj a ∘ₗ L))
    rw [key (Submodule.subtype _) h eq, key li.lm _ fun y m => by show τ₀ u (G y).1 = τ y _ (sl h y); rw [T.left, eq y m]]; rfl
  · obtain ⟨r, k⟩ := k
    have hm : f ∈ (FaceEndSystem H).sub [] := by
      have m : f ∈ ite _ _ (⊥ : Submodule R _) := m
      split_ifs at m
      · rwa [show (FaceEndSystem H).sub [] = _ from if_pos (by simp [Shares])]
      · rw [show f = 0 from m]; exact zero_mem _
    ext ⟨a, y⟩
    rw [List.map_id, app]
    by_cases hy : y ∈ triInv n n' X b S'
    · have e (f : _ → H.W) : sl (Pl.coef (parFund n n' X b) (X.zetaLattice S' (cong p K _)) (parKer X b S' la f) u t) y =
          fun a => parFund n n' X b (u.map (X.zetaLattice S' (cong p K _) · (a, y))) t • X.zetaKernel S' (cong p K _) stdTest la f (a, y) :=
        funext fun a => congrArg _ (Set.indicator_of_mem (s := {z : Pt _ _ K | z.2 ∈ tri n n' X b}) (a := (a, y)) hy.1 _)
      have := T.right y hy (v.map Vx.g) f hm la hl (fun ℓ => parFund n n' X b (u.map ℓ) t)
      rw [← e, ← e] at this
      exact congrFun (this (sl_mem k y)) a
    · rw [sl_zero k hy, (T.lin _ _).zero]
      suffices z : parKer X b S' la (τ₀ (v.map Vx.g) f) (a, y) = 0 from (smul_eq_zero_of_right (parFund n n' X b (u.map (X.zetaLattice S' (cong p K _) · (a, y))) t) z).symm
      refine Set.indicator_apply_eq_zero.2 fun t => finsum_eq_zero_of_forall_eq_zero fun x => if_neg fun e => ?_
      exact hy ⟨t, x.out * a⁻¹, by rw [Units.val_mul, ← Matrix.smul_mul, e, Matrix.smul_mul, Units.mul_inv_cancel_right]⟩

end TraceCommutes
end ArtinAllFields.EF.Op.Bd
