import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.ColumnLocality
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.LeviPushforward
import Gln.ArtinConjecture.AllFields.Chains.CapCommutation
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)

open Swap in
open ArtinSoluble.Z.K (map_cob cob_mem) in
theorem cap_swap {Γ Γ' Δ I J L A B : Type} [Group Γ] [Group Γ'] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {Φ : Sys R Γ I A}
    {Ψ : Sys R Γ' J B} {Θ : Sys R Δ L W} {q π g c q' π' g' k q₂ π₂ g₂ c₂} (h : Φ.IsCocycle Ψ q π g c) (h' : Ψ.IsCocycle Θ q' π' g' k) (b : Φ.IsCap Θ q₂ π₂ g₂ c₂)
    (v : Φ.Valid) (w : Ψ.Valid) (u : Θ.Valid) (ev : Even (g' * g)) (pos : g' + g ≠ 0) (hq : q₂ = q' ∘ q) (hπ : π₂ = π' ∘ π) (hg : g₂ = g' + g)
    (e : ∀ t, t.length = g' + g + 1 → ∀ a ∈ Φ.sub t, c₂ t a = k ((t.drop (t.length - (g' + 1))).map π) (c (t.take (t.length - g')) a)) :
    Htpy R (-(g' + g : ℕ)) (Ψ.cap Θ π' g' k ∘ₗ Φ.cap Ψ π g c) (Φ.cap Θ π₂ g₂ c₂) := by
  subst hq hπ hg
  obtain ⟨a, ea⟩ := h'.1.comp h.1 v w u
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  rw [ea, hN]; rw [hN] at a b
  obtain ⟨z, hz⟩ := exists_cupOne g' g
  refine (isCap_sum z (fun _ x f a => k ((List.ofFn (x ∘ f.1)).map π) (c (.ofFn (x ∘ f.2)) a)) u a.act fun s t l f => ?_).htpy a b v u fun s t l n a m => ?_
  · obtain ⟨l₁, p₁⟩ := Swap.face h.1 v (List.Subset.trans (sub_get f.2) l) List.length_ofFn
    obtain ⟨l₂, p₂⟩ := Swap.face h'.1 w (List.map_subset π (List.Subset.trans (sub_get f.1) l)) (by simp)
    refine ⟨⟨fun a m b n => by rw [l₁.add a m b n, l₂.add _ (p₁ a m).2.1 _ (p₁ b n).2.1], fun r a m => by rw [l₁.smul r a m, l₂.smul r _ (p₁ a m).2.1]⟩, fun a m => ?_⟩
    obtain ⟨x, y, z⟩ := p₁ a m
    obtain ⟨x', y', z'⟩ := p₂ _ y
    rw [List.map_map] at y' z'
    exact ⟨fun γ => by rw [Function.comp_apply, ← x', ← x, ← h.1.list_act]; simp only [List.map_ofFn]; rfl, y', z' ∘ z⟩
  let P := (Θ.null ((s.map π).map π')).mkQ
  have := hz I _ (fun t r => P (k (t.map π) (c r a))) t (by omega) (fun x lx y ly ex ey => by
    rw [← map_cob, ← cob_map π (k · (c y a))]
    exact (Submodule.Quotient.mk_eq_zero _).2 (h'.closed _ _ (List.map_subset π (List.Subset.trans lx l)) (by simpa) _ (h.sub s y (List.Subset.trans ly l) ey a m))) fun x lx y ly ex ey => by
    obtain ⟨l₂, p₂⟩ := Swap.face h'.1 w (List.map_subset π (List.Subset.trans lx l)) (by simpa)
    have mem : ∀ r ⊆ y, r.length + 1 = y.length → c r a ∈ Ψ.sub (s.map π) := fun r lr _ => h.sub s r (List.Subset.trans lr (List.Subset.trans ly l)) (by omega) a m
    rw [← map_cob, ← l₂.apply_cob mem]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((p₂ _ (cob_mem mem)).2.2 (h.closed s y (List.Subset.trans ly l) ey a m))
  rw [← List.map_map, ← Submodule.Quotient.eq]
  show P _ = P _
  simp only [map_sub, map_cob, map_finsuppSum, map_zsmul, cup]
  rw [e t (by omega) a (v.sub_anti (List.ne_nil_of_length_eq_add_one n) l m)]
  rwa [ev.neg_one_pow, one_smul] at this

open ArtinSoluble.Z.K (map_cob cob_mem cob_congr) in
theorem sub_cob {Γ Δ I J A : Type} [Group Γ] [Group Δ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} {Ψ : Sys R Δ J W} {q π g c x}
    (h : Φ.IsCocycle Ψ q π g c) (k : ∀ g, Φ.IsCap Ψ q π g x) (v : Φ.Valid) (w : Ψ.Valid) (pos : g ≠ 0) :
    Φ.IsCocycle Ψ q π g (fun t a => c t a - cob (x · a) t) ∧ Htpy R (-g) (Φ.cap Ψ π g c) (Φ.cap Ψ π g fun t a => c t a - cob (x · a) t) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  have f {s t r : List I} (l : t.length = g + 1 + 1) (le : r ⊆ s) (e : r.length + 1 = t.length) := Swap.face (k g) v le (by omega)
  have a : Φ.IsCap Ψ q π (g + 1) fun t a => c t a - cob (x · a) t := by
    refine ⟨h.act, fun t l => .of_comb fun r a ma b mb => ?_, fun γ t l a m => ?_,
      fun s t le l a m => sub_mem (h.sub s t le l a m) (cob_mem fun u lu e => ((f l (List.Subset.trans lu le) e).2 a m).2.1),
      fun s t le l a m z => sub_mem (h.null s t le l a m z) (cob_mem fun u lu e => ((f l (List.Subset.trans lu le) e).2 a m).2.2 z)⟩
    · rw [(h.lin t l).comb r ma mb, cob_congr (c := (x · (r • a + b))) fun u lu e => (f l lu e).1.comb r ma mb, ArtinSoluble.Z.K.cob_add,
        ← show r • cob (x · a) t = cob (r • x · a) t from map_cob (DistribSMul.toAddMonoidHom W r) ..]
      module
    · rw [h.eqv γ t l a m, cob_map, (w.lin _).map_sub]
      exact congrArg _ ((cob_congr fun u lu e => ((f l lu e).2 a m).1 γ).trans (map_cob (w.lin (q γ)).mk' (x · a) t).symm)
  exact ⟨⟨a, fun s t le l a m => by simpa [ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_cob] using h.closed s t le l a m⟩, (k g).htpy h.1 a v w (by simp)⟩

variable {X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {H : Hyp n R X S} {φ : GA K (n + 1) → GA K n → H.W} (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O)

variable (χ O H) in
def faceKernelCap (c : List (FVx n K) → Set (Mat K (n + 1) n) → R) (s : List (FVx n K)) (φ : GA K (n + 1) → GA K n → H.W) : GA K (n + 1) → H.W :=
  integ (c s) fun y a => ker X S χ O φ (a, y)

theorem shares_hi {s : List (FVx n K)} {F} (sh : Shares (s.map Prod.fst) (F, if b then n else 0)) : Shares (s.map upperPairVertex) (F, if b then ⊤ else ⊥) := by
  simp only [Shares, List.forall_mem_map] at sh ⊢
  split_ifs at sh ⊢ <;> exact fun v q => ⟨by simpa using sh v q, by simp⟩

theorem faceKernelCap_zero {c : _ → _ → R} {s} (e : c s ∅ = 0) : faceKernelCap χ O H c s 0 = 0 := by
  have z : ker X S χ O (0 : GA K (n + 1) → GA K n → H.W) = 0 := funext fun _ => by_contra fun ne => let ⟨_, _, k, _⟩ := ThetaLiftFace.ker_ne ne; k rfl
  rw [faceKernelCap, z]; exact integ_zero e

include h ch sm

theorem slice_sub (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) {y} (st : X.Stable .univ (endSub n K b, if b then ⊤ else ⊥) y) {s}
    (sh : Shares s (endSub n K b)) : (fun a => ker X S χ O φ (a, y)) ∈ (X.parSys S b H.π χ H.𝓘).sub s := by
  rw [End.parSys_sub sh]
  refine ⟨(mem_schwartzTensor.1 (ThetaLiftFace.ker_mem h ch sm m)).2 y, fun a al => by_contra fun ne => ?_⟩
  obtain ⟨g, x, -, dom⟩ := ThetaLiftFace.ker_ne ne
  refine (ThetaLiftFace.survive h.lev h.pos h.proper (dom _ _ st) (fun e => ?_) al).1
  split_ifs at e
  · simpa using EndAndLeviPositions.end_le (b := !b) h.pos (le_top.trans e.ge)
  · simpa using EndAndLeviPositions.end_le (c := !b) h.pos (e.trans_le bot_le)

omit ch sm in
theorem slice_null {s : List (FVx n K)} (s0 : s ≠ []) (o : (faceFib n K b).ok (s.map Prod.fst)) (z : φ ∈ ((face n X S O b).tot (base χ H)).null s) {y}
    (su : y ∈ (fSite n R X b).supp s) : (fun a => ker X S χ O φ (a, y)) ∈ (H.high χ {b}).null (s.map forget) := fun a al => by_contra fun ne => by
  obtain ⟨g, x, ne, dom⟩ := ThetaLiftFace.ker_ne ne
  obtain ⟨⟨F, i⟩, sh, e, n₀, n₁, n₂⟩ | z := CorrespondenceFibre₃.mem_null.1 z
  · obtain ⟨b', q, rfl⟩ : ∃ b : Bool, F ≠ (if b then ⊤ else ⊥) ∧ i = if b then n else 0 :=
      (show i = 0 ∨ i = n by dsimp only at e; split_ifs at e <;> omega).elim (fun e => ⟨false, fun f => n₀ (Prod.ext f e), e⟩) fun e => ⟨true, fun f => n₂ (Prod.ext f e), e⟩
    obtain ⟨rfl, r⟩ := ThetaLiftFace.survive h.lev h.pos h.proper (dom _ _ (su _ (shares_hi b' sh))) q
      (al F (List.forall_mem_map.2 fun v r => ⟨_, sh _ (List.mem_map_of_mem r), rfl⟩))
    have mv := List.mem_map_of_mem (f := Prod.fst) (s.head_mem s0)
    exact n₁ (Prod.ext (((s.head s0).1.chain.total (sh _ mv) (o.2 _ mv)).elim (fun l => Submodule.eq_of_le_of_finrank_eq l.1 r)
      fun l => (Submodule.eq_of_le_of_finrank_eq l.1 r.symm).symm) rfl)
  · refine ne (z g x fun G sh => ?_)
    obtain ⟨F, k, st⟩ := Cx.Tr.partner al (show y ∈ Cx.Tr.supp X (X.shape _ _ R) Prod.fst s by rw [Cx.Tr.supp, List.map_map]; exact su) o.1
      (List.Subset.refl _) G sh (Cx.Tr.isShape X)
    exact (dom F G st).down h.lev k

theorem isCap_faceKernelCap {c} (co : (fSite n R X b).IsCochain c) (d : ∀ s, IsDist .univ (c s)) (v : ((face n X S O b).tot (base χ H)).Valid) (g) :
    ((face n X S O b).tot (base χ H)).IsCap (X.parSys S b H.π χ H.𝓘) Prod.fst forget g (faceKernelCap χ O H c) := by
  have sc {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) := ThetaLiftFace.isSch_ker sm (ThetaLiftFace.sub_cases m).1 h.lev.finite
  have mem {s t φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) (le : t ⊆ s) (M : Submodule R _)
      (k : (faceFib n K b).ok (s.map Prod.fst) → ∀ y ∈ (fSite n R X b).supp s, (fun a => ker X S χ O φ (a, y)) ∈ M) : faceKernelCap χ O H c t φ ∈ M := by
    obtain rfl | o := (ThetaLiftFace.sub_cases m).2
    · rw [faceKernelCap_zero (d t).empty]; exact M.zero_mem
    refine (Submodule.Quotient.mk_eq_zero M).1 ((integ_map (d t) (sc m) M.mkQ).symm.trans (integ_eq_zero ((sc m).comp _ M.mkQ.map_zero) fun U u sub => ?_))
    exact co.supp t U (fun v m => o.2 _ (List.mem_map_of_mem (le m))) u (Set.disjoint_left.2 fun y a su =>
      sub a ((Submodule.Quotient.mk_eq_zero M).2 (k o y fun F sh => su F fun v m => sh v (List.map_subset _ le m))))
  refine ⟨fun γ v => Cx.Tr.forget_act γ.1.1 v.1 v.2 v.2, fun t _ => .of_comb fun r a ma c mc => ?_, fun γ t _ φ m => ?_,
    fun s t le _ φ m => mem m le _ fun o y su => slice_sub b h ch sm (ThetaLiftFace.sub_cases m).1 (su _ (shares_hi b o.2))
      (List.forall_mem_map.2 fun v r => ⟨_, o.2 _ (List.mem_map_of_mem r), rfl⟩),
    fun s t le l φ m z => mem m le _ fun o y => slice_null b h (by rintro rfl; simp [List.subset_nil.1 le] at l) o z⟩
  · rw [faceKernelCap, faceKernelCap, faceKernelCap, ThetaLiftFace.ker_comb sm (ThetaLiftFace.sub_cases ma).1 (ThetaLiftFace.sub_cases mc).1, ← integ_smul (d t) (sc ma), ← integ_add (d t) ((sc ma).const_smul r) (sc mc)]; rfl
  let L := LinearMap.funLeft R H.W ((X.emb γ.1.1)⁻¹ * ·)
  have o := homeo_mvMat (X := X) (γ.1.1, γ.2.1)
  have e (y) : (fun a => ker X S χ O (((face n X S O b).tot (base χ H)).ρ γ φ) (a, X.mvMat (γ.1.1, γ.2.1) y)) = L fun a => ker X S χ O φ (a, y) :=
    funext fun a => (ThetaLiftFace.ker_act sm (ThetaLiftFace.sub_cases m).1 (γ.1.1, γ.2) _).trans (by simp [L, Side.mv, Side.mvMat, Matrix.mul_assoc]; simp [← Matrix.mul_assoc])
  obtain rfl | ok := (ThetaLiftFace.sub_cases m).2
  · rw [(v.lin γ).map_zero, faceKernelCap_zero (d _).empty, faceKernelCap_zero (d _).empty]; rfl
  refine .trans ?_ (integ_map (d t) (sc m) L)
  rw [faceKernelCap, ← integ_image o.surjective]
  rw [funext e]
  exact integ_congr ((sc m).comp L rfl) fun U u _ => (one_mul _).symm.trans (co.sym _ ⟨γ, rfl⟩ t U (List.forall_mem_map.1 ok.2) u)

theorem exists_faceKernelCap {c : Ker (n + 1) n K R} (hc : X.IsKernel c) {c' : _ → _ → R} (d' : ∀ s, c' s ∅ = 0) (ex : (fSite n R X b).IsExact fun s U => c (s.map upperPairVertex) U - c' s U)
    (v : ((face n X S O b).tot (base χ H)).Valid) (w : (X.parSys S b H.π χ H.𝓘).Valid) :
    ∃ k, ((face n X S O b).tot (base χ H)).IsCocycle (X.parSys S b H.π χ H.𝓘) Prod.fst forget (deg K * (n + 1) * n) k ∧
      Htpy R (-(deg K * (n + 1) * n : ℕ)) (facePushforward χ O b H c) (Sys.cap _ _ forget (deg K * (n + 1) * n) k) ∧
      ∀ s, ∀ φ ∈ ((face n X S O b).tot (base χ H)).sub s, k s φ = faceKernelCap χ O H c' s φ := by
  obtain ⟨x, co, d, e⟩ : ∃ x, (fSite n R X b).IsCochain x ∧ (∀ s, IsDist .univ (x s)) ∧
      ∀ s U, (fSite n R X b).allowed s → IsTest .univ U → c (s.map upperPairVertex) U - c' s U = cob (x · U) s := by
    obtain ⟨x, co, e⟩ := ex
    have d (s) : IsDist .univ (if (fSite n R X b).allowed s then x s else 0) := by split_ifs with a; exacts [co.dist s a, by simp [IsDist]]
    refine ⟨_, ⟨by simp [co.nil], fun s _ => d s, fun s U a => by rw [if_pos a]; exact co.supp s U a, fun γ m s U a => ?_⟩, d,
      fun s U a t => (e s U a t).trans (ArtinSoluble.Z.K.cob_congr fun r le _ => by rw [if_pos (by exact fun v m => a v (le m))])⟩
    rw [if_pos a, if_pos]; exact co.sym γ m s U a
    obtain ⟨γ, rfl⟩ := m
    exact List.forall_mem_map.2 fun v m => ⟨_, a v m, Prod.ext γ.1.2 rfl⟩
  obtain ⟨a, ht⟩ := sub_cob (ThetaLiftFace.cocycle_face h ch sm hc b) (isCap_faceKernelCap b h ch sm co d v) v w (by simp [h.pos])
  refine ⟨_, a, ht, fun s φ m => ?_⟩
  have sc := ThetaLiftFace.isSch_ker sm (ThetaLiftFace.sub_cases m).1 h.lev.finite
  have : faceCap X S χ O c s φ = faceKernelCap χ O H (fun s => c (s.map upperPairVertex)) s φ := funext fun a => by
    rw [faceCap, push, List.map_map]; exact integ_map (hc.dist _ trivial) sc (LinearMap.proj (φ := fun _ => H.W) a)
  obtain rfl | ok := (ThetaLiftFace.sub_cases m).2
  · simp [this, faceKernelCap_zero, (d _).empty, d', (hc.dist _ trivial).empty]
  simp only [this, faceKernelCap]
  rw [sub_eq_iff_eq_add, ← integ_cob (fun t _ => d t) sc, ← integ_add_left (d' s) (by simp [(d _).empty]) sc]
  exact integ_congr sc fun U t _ => eq_add_of_sub_eq' (e s U (List.forall_mem_map.1 ok.2) t)

omit sm
variable {b} {tr : List (Col n X b × GA K n) → Set (Col n X b) → R} (T : IsColTr X S b tr)
include T

theorem cocycle_frames (F : GA K n → FVx n K × Bool → RVx n X b) (ct : ∀ v, Continuous fun a => (F a v).1) (snd : ∀ a v, (F a v).2 = (F 1 v).2)
    (onS : ∀ a a', part S a = part S a' → F a = F a') (eqv : ∀ (γ : par (endSub n K b) × GeneralLinearOver K n × GA K 1) a (v : FVx n K) i,
      F a ((γ.1.1 • v.1, γ.2.1 • v.2.1, γ.2.2 * v.2.2), i) = mvR X S b γ.1 (F ((X.emb (lq n K b γ.1).1)⁻¹ * a * X.emb γ.2.1) (v, i))) :
    (Swap.dbl ((face n X S O b).tot (base χ H))).IsCocycle ((lev n X S O).tot (base χ H)) (Prod.map (lq n K b) id) (Prod.map (toLev b) id ∘ Prod.fst) (2 * (deg K * n))
      fun s φ m => integ (radTr X S b tr (s.map (F m.1))) fun u => φ (X.cell b u m) := by
  have c := rad_co h.lev T ch
  have d (s) : IsDist .univ (radTr X S b tr s) := c.dist s trivial
  have mem {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) := Tr.mem_tests_sch_iff.1 (Tr.cl_mem (X := X) b (CorrespondenceFibre₃.mem_sub.1 m).1)
  have sc {s φ} (a : φ ∈ ((face n X S O b).tot (base χ H)).sub s) (m) : IsSch .univ fun u => φ (X.cell b u m) := isSchwartz_slice_of_t2 (mem a).1 m
  have e (s : List (FVx n K)) : (s.map (Prod.map (toLev b) id)).map Prod.fst = (s.map Prod.fst).map (toLev b) := by simp
  have lc (s : List _) (U) (t : IsTest .univ U) : IsLocallyConstant fun a => radTr X S b tr (s.map (F a)) U := by
    simp only [radTr, fibrewiseCupProduct, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, show ∀ a, Prod.snd ∘ F a = fun v => (F 1 v).2 from fun a => funext (snd a)]
    generalize List.map (fun v => (F 1 v).2) _ = r
    have k : IsSch .univ fun q => X.cellTr n R S b r (Prod.mk q ⁻¹' cone X S b U) :=
      isSchwartz_measure_fibre (fun _ => ((cell_co n R X b h.lev).dist r trivial).empty) (fun _ _ => .const _) (test_cone h.lev t)
    simp only [k.integ_eq (T.dist _).empty, ← Finset.sum_fn]
    refine Finset.sum_induction _ IsLocallyConstant (fun _ _ x y => x.add y) (.const 0) fun x _ => ?_
    obtain rfl | ne := eq_or_ne x 0
    exacts [.of_constant _ (by simp), (T.smooth _ (fun v a => (F a v).1) ct (k.fibre ne)).comp (· • x)]
  generalize radTr X S b tr = Θ at c d lc
  refine ⟨⟨fun γ i => Prod.ext (toLev_smul γ.1.2 _) rfl, fun t _ => ⟨fun _ a _ c => funext fun m => integ_add (d _) (sc a m) (sc c m),
    fun r _ a => funext fun m => integ_smul (d _) (sc a m) r⟩, fun γ t _ φ a => funext fun m => ?_, fun s t _ _ φ a => ?_, fun s t le l φ a k => ?_⟩,
    fun s t _ _ φ a => Set.mem_of_eq_of_mem (funext fun m => ?_) (Submodule.zero_mem _)⟩
  · have k (u : Fin n → Af K) : ((face n X S O b).l γ.1)⁻¹ * X.cell b u m * (face n X S O b).r γ.2 =
        X.cell b (Tr.af γ.1⁻¹ u) (((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2) := by
      have := EndMap.emb_cell X b γ.1⁻¹ u m
      rw [← Tr.af, Subgroup.coe_inv, map_inv, map_inv, map_inv, EndMap.em] at this
      simp only [big_l, big_r, lev_l, lev_r, MonoidHom.comp_apply, Subgroup.subtype_apply, this]
      simp only [Side.cell, map_mul, mul_assoc]
    have e : (t.map ((Swap.dbl ((face n X S O b).tot (base χ H))).act γ)).map (F m.1) =
        (t.map (F (((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2).1)).map (mvR X S b γ.1) := by
      rw [List.map_map, List.map_map, onS (_ * m * _).1 ((X.emb (lq n K b γ.1).1)⁻¹ * m.1 * X.emb γ.2.1) (by
        show part S ((X.emb (lq n K b γ.1).1)⁻¹ * m.1 * part S (X.emb γ.2.1)) = _
        simp [part_part])]
      exact List.map_congr_left fun v _ => eqv γ m.1 v.1 v.2
    rw [e]
    simp only [Swap.dbl, CorrespondenceFibre₃.tot_ρ, Prod.map_fst, Prod.map_snd, id] at k ⊢
    simp only [k]
    generalize ((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2 = m
    have w := (valid_base (H := H) (χ := χ)).lin γ.2
    refine (integ_move (e := Tr.af γ.1) (Tr.afH γ.1).surjective (dist_image (Tr.afH γ.1).isHomeomorph (d _)) 1 (c.sym _ ⟨γ.1, rfl⟩ _ · trivial)
      ((sc a m).comp _ w.map_zero) fun u => ?_).trans (integ_map (d _) (sc a m) w.mk')
    rw [← Tr.af_mul_apply₂, inv_mul_cancel, Tr.af_one_apply, one_smul]
  on_goal 3 =>
    rw [ArtinSoluble.Z.K.cob_apply, ← integ_cob (fun _ _ => d _) (sc a m)]
    exact integ_eq_zero (sc a m) fun U u _ => (cob_map _ (Θ · U) t).symm.trans (c.closed _ U trivial u)
  all_goals
    rw [← List.map_map]
    obtain o | rfl := (CorrespondenceFibre₃.mem_sub.1 a).2
    swap; exact Set.mem_of_eq_of_mem (funext fun m => integ_zero (d _).empty) (Submodule.zero_mem _)
  · refine CorrespondenceFibre₃.mem_sub.2 ⟨?_, .inl (e _ ▸ (ThetaLiftFlags.face_admissible_iff_levi o.2).1 o)⟩
    rw [List.map_map]
    have := isSchwartz_fibreIntegral (μ := fun m : LeviBlockGroup n (Af K) => Θ (t.map (F m.1))) (fun _ => (d _).empty) (fun U u => (lc t U u).comp_continuous continuous_fst) (mem a).1
    refine ⟨this,
      fun m => integ_mem (d _).empty (sc a m) fun u => (mem a).2.1 (m, u), fun x hx m => ?_⟩
    dsimp only
    rw [onS (m * x).1 m.1 (by simp [(ThetaLiftFace.mem_congruenceAwayFromPlaces.1 hx.1).1])]
    exact congrArg _ (funext fun u => (mem a).2.2 u x hx m)
  · refine CorrespondenceFibre₃.mem_null.2 ((CorrespondenceFibre₃.mem_null.1 k).imp (fun k => e _ ▸ (ThetaLiftFlags.bd_iff h.pos o.2 (by
      simp only [ne_eq, List.map_eq_nil_iff]; rintro rfl; simp [List.subset_nil.1 le] at l)).1 k) fun k m => ?_)
    rw [List.map_map]; exact integ_mem (d _).empty (sc a m) fun _ => k _

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
