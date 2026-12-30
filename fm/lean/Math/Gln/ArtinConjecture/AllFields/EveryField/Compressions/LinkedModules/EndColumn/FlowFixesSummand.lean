import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.NilpotentIdeal
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.SolutionCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module Sh.RegularPoints
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n c₀ n₀ : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] {P : Sol D.K n B}
open Gal.Det
open TrivSqZeroExt hiding map

theorem sub_congr [IsCNL B] [Algebra O B] (le : c₀ + n₀ ≤ n) (φ ψ : 𝒰 O D.K n →ₐ[O] B) (a : IsLocalHom φ) (b : IsLocalHom ψ)
    (e : ((uS O D.K n).map φ).sub c₀ n₀ = ((uS O D.K n).map ψ).sub c₀ n₀) (r) : φ (subMap O D.K n c₀ n₀ r) = ψ (subMap O D.K n c₀ n₀ r) := by
  have k (ψ : 𝒰 O D.K n →ₐ[O] B) (l : IsLocalHom ψ) : ψ (subMap O D.K n c₀ n₀ r) = (((uS O D.K n).map ψ).sub c₀ n₀).hom O r := by
    have : IsLocalHom (subMap O D.K n c₀ n₀) := inferInstanceAs (IsLocalHom (Ser.ev O _))
    have := RankInduction₂.FlaggedLoci.analyticLocalRing_of_isLocalHom ψ
    have := Rep.local_comp ψ (subMap O D.K n c₀ n₀)
    have : IsLocalHom (ψ : 𝒰 O D.K n →+* B) := ⟨l.1⟩
    rw [← ψ.coe_toRingHom, ← Summands₂.sub_map, ← map_subMap le]
    exact AlgHom.congr_fun (Sol.hom_map (ψ.comp (subMap O D.K n c₀ n₀))).symm r
  rw [k φ a, k ψ b, e]

theorem eta_eq [IsDomain B] {P Q : Sol D.K n (DualNumber B)} (hQ : IsSol S Q) (hP : IsSol S P) (t' : Q.t = 0) (t : P.t = 0) (x : Q.x = P.x)
    (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → Function.Injective fun i => ((P.x (frob v.1)).y i i).fst) : Q.η = P.η := funext fun v => by
  by_cases m : v.1 ∈ S.primes
  swap; · rw [hQ.η_zero v m, hP.η_zero v m]
  have k {P : Sol D.K n (DualNumber B)} (h : IsSol S P) (t : P.t = 0) :
      (Matrix.vandermonde fun i => (P.x (frob v.1)).y i i - 1).mulVec (P.η v) = fun i => (P.x (tau v.1)).y i i - 1 := funext fun i => by
    rw [h.chart v, t, ← MatrixVectorAlgebra.mk_y (P.x (frob v.1)).y 0, ← MatrixVectorAlgebra.poly_y]
    simp [MatrixVectorAlgebra.poly, Matrix.sum_apply, pow_diag, Matrix.mulVec, dotProduct, mul_comm]
  have e := k hQ t'
  rw [x, ← k hP t, ← sub_eq_zero, ← Matrix.mulVec_sub] at e
  have ne : fstHom B B B (Matrix.vandermonde fun i => (P.x (frob v.1)).y i i - 1).det ≠ 0 := by
    simpa [Matrix.det_vandermonde, map_prod] using Matrix.det_vandermonde_ne_zero_iff.2 (sep v m)
  generalize Matrix.vandermonde (fun i => (P.x (frob v.1)).y i i - 1) = V at e ne
  replace e := congrArg V.adjugate.mulVec e
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at e
  suffices ∀ a, V.det * a = 0 → a = 0 from sub_eq_zero.1 (funext fun i => this _ (congrFun e i))
  intro a e
  have z : a.fst = 0 := (mul_eq_zero_iff_left ne).1 (congrArg fst e)
  exact TrivSqZeroExt.ext z ((mul_eq_zero_iff_left ne).1 (by simpa [z] using congrArg snd e))

theorem sub_eq [IsDomain B] [IsLocalRing (DualNumber B)] (le : c₀ + n₀ ≤ n) {P Q : Sol D.K n (DualNumber B)} (hQ : IsSol S Q) (hP : IsSol S P) (mQ : ∀ a, Q.co a ∈ maximalIdeal _)
    (mP : ∀ a, P.co a ∈ maximalIdeal _) (e : Q.toLoc = P.toLoc) (t : P.t = 0) (x : ∀ g, ∃ M : MatrixVectorAlgebra n B, cut le M = 0 ∧ Q.x g = groupLaw₂ 0 (toEl (.du 1 M)) (P.x g))
    (j : ∀ v, ∃ M : MatrixVectorAlgebra n B, cut le M = 0 ∧ Q.j v = groupLaw₂ 0 (toEl (.du 1 M)) (P.j v))
    (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → Function.Injective fun i => ((P.x (frob v.1)).y i i).fst) : Q.sub c₀ n₀ = P.sub c₀ n₀ := by
  have k {g h : El n (DualNumber B)} (m : ∀ a : ElementCoordinate n, a.val h ∈ maximalIdeal _) : (∃ M : MatrixVectorAlgebra n B, cut le M = 0 ∧ g = groupLaw₂ 0 (toEl (.du 1 M)) h) → submatrixElement c₀ n₀ P.t g = submatrixElement c₀ n₀ P.t h := by
    rintro ⟨M, z, rfl⟩
    rw [cut_eq_zero] at z
    rw [t, Summands₂.Ends.submatrixElement_mul (t := 0) (fun _ _ => rfl) le (Summands₂.isUnit_mn (by rintro (_ | _) <;> simp [ElementCoordinate.val, isUnit_iff_isUnit_fst, Matrix.one_apply, apply_ite fst])) (Summands₂.isUnit_mn m),
      show submatrixElement c₀ n₀ 0 (toEl (.du 1 M)) = 1 from El.ext (Matrix.ext fun i l => by by_cases e : i = l <;> simp [Summands₂.submatrixElement_y, z, Matrix.one_apply, (Summands₂.sh_inj le).eq_iff, e])
        (funext fun j => by simp [Summands₂.submatrixElement_e, Summands₂.blockParameter_eq le, z]), one_groupMul]
  obtain ⟨L, Qx, _, _⟩ := Q
  obtain rfl : L = P.toLoc := e
  replace x := funext fun g => k (fun a => mP (.x g a)) (x g)
  have z : Summands₂.Ends c₀ n₀ P.t := fun j _ => congrFun t j
  have t := (congrArg (blockParameter₂ c₀ n₀) t).trans subT_zero
  exact Sol.ext rfl rfl rfl rfl x (eta_eq (Summands₂.isSol_sub hQ mQ le z) (Summands₂.isSol_sub hP mP le z) t t x fun v m => (sep v m).comp (Summands₂.sh_inj le)) (funext fun v => k (fun a => mP (.j v a)) (j v))

variable [IsCNL B]

theorem flow_clear [Field k] [Algebra B k] [IsFractionRing B k] {X : D.K.G → MatrixVectorAlgebra n B} {H M η} (h : IsFlow S T B (fun g => (X g).map (algebraMap B k)) H M η) :
    ∃ u : B, u ≠ 0 ∧ ∃ H' M' η', IsFlow S T B X H' M' η' ∧ (∀ v ∈ S.primes, (M' v).map (algebraMap B k) = u • M v) ∧ ∀ g, (H' g).map (algebraMap B k) = u • H g := by
  obtain ⟨ι, hι⟩ := exists_lgMap (n := n) (B := B) (k := k)
  have i₀ := IsFractionRing.injective B k
  have inj : Function.Injective ι := fun a c e => by
    rw [hι, hι] at e
    ext i l
    exacts [i₀ (congrArg (·.y i l) e), i₀ (congrArg (·.u i) e)]
  have den (N : Submodule B (MatrixVectorAlgebra n k)) (fg : N.FG) : ∃ u : B, u ≠ 0 ∧ N ≤ (LinearMap.range ι.toLinearMap).comap (LinearMap.lsmul B _ u) := by
    obtain ⟨s, rfl⟩ := fg
    obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B)
      fun x : s × (Fin (n + 1) × Fin (n + 1) ⊕ Fin n) => x.2.elim (fun a => x.1.1.y a.1 a.2) x.1.1.u
    choose c hc using hu
    exact ⟨u, nonZeroDivisors.coe_ne_zero u, Submodule.span_le.2 fun a m =>
      ⟨.mk (.of fun i l => c (⟨a, m⟩, .inl (i, l))) fun j => c (⟨a, m⟩, .inr j), by ext <;> simp [hι, hc]⟩⟩
  obtain ⟨N, fg, mem, -⟩ := h.cont
  obtain ⟨u, ne, le⟩ := den _ ((fg.sup (Submodule.fg_span (S.primes.finite_toSet.image M))).sup
    (Submodule.fg_span ((T.primes \ S.primes).finite_toSet.image fun w => MatrixVectorAlgebra.mk (.diagonal (η w)) 0)))
  simp only [sup_le_iff, Submodule.span_le, Set.image_subset_iff] at le
  choose H' hH using show ∀ g, ∃ a, ι a = u • H g from fun g => le.1.1 (mem g)
  choose! M' hM using show ∀ v ∈ S.primes, ∃ a, ι a = u • M v from le.1.2
  choose η' hη using show ∀ w i, ∃ a, algebraMap B k a = u • η w i from fun w i => (em (w ∈ T.primes \ S.primes)).elim
    (fun m => (le.2 m).elim fun a e => ⟨a.y i i, by simpa [hι] using congrArg (·.y i i) e⟩) fun m => ⟨0, by simp [h.zero w m]⟩
  refine ⟨u, ne, H', M', η', ⟨fun g g' => inj (by simp [hH, h.mul, ← hι]), ?_, fun g m => inj (by simp [hH, h.unr g m]),
    fun v m g d => inj (by simp [hH, hM v m, h.old v m g d, ← hι, smul_sub]), fun w m => funext fun i => i₀ (by simp [hη, h.zero w m]),
    fun w m => Matrix.map_injective i₀ ?_⟩, fun v m => hι _ ▸ hM v m, fun g => hι _ ▸ hH g⟩
  · exact IsCont.of_injective ι.toLinearMap inj ((h.cont.const_smul u).congr fun g => (hH g).symm)
  · beta_reduce
    rw [← MatrixVectorAlgebra.map_y, ← hι, hH, map_orderPolyShift]
    simp [h.new w m, orderPolyShift, hη, Finset.smul_sum]

set_option maxHeartbeats 400000 in
theorem flow_tan [IsDomain B] [Algebra O B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (eP : (uS O D.K n).map f = P) (hP : IsSol S P) (t : P.t = 0) (l : S ≤ T)
    {X : D.K.G →* MatrixVectorAlgebra n B} (cx : IsCont B X) (el : ∀ g, toEl (X g) = P.x g) (unr : ∀ g ∈ inertiaOff D.K.G S.set, X g = 1) {H M η} (h : IsFlow S T B X H M η)
    (le : c₀ + n₀ ≤ n) (H0 : ∀ g, cut le (H g) = 0) (M0 : ∀ v ∈ S.primes, cut le (M v) = 0) (sep : ∀ v : TamePrime D.K, v.1 ∈ T.primes → Function.Injective fun i => (P.x (frob v.1)).y i i) :
    ∃ d ∈ Tan f (sols O n T), (∀ a, d (subMap O D.K n c₀ n₀ a) = 0) ∧ (∀ a, d (toLoc O D.K n a) = 0) ∧ (∀ g i, d (((uS O D.K n).x g).y i i) = (H g).y i i) ∧ ∀ v i, d ((uS O D.K n).η v i) = η v i := by
  have := RankInduction₂.FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have := RankInduction₂.FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_inl_iff.1⟩
  have h₀ := hP.map (inlHom B B)
  have t₀ : (P.map (inlHom B B)).t = 0 := by ext1; simp [t]
  have ey (g) : (X g).y = (P.x g).y := congrArg El.y (el g)
  let Q : Sol D.K n (DualNumber B) := ⟨(P.map (inlHom B B)).toLoc, fun g => toEl (.du (X g) (H g)), fun w i => inl (P.η w i) + inr (η w i),
    fun v => groupLaw₂ 0 (toEl (.du 1 (M v))) ((P.map (inlHom B B)).j v)⟩
  have cd {f f' : D.K.G → B} (a : IsCont B f) (c : IsCont B f') : IsCont (DualNumber B) fun g => (inl (f g) + inr (f' g) : DualNumber B) :=
    Univ.cont_map (inlHom B B) (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) (.id _) (fun _ => rfl)
      ((a.map (inlAlgHom B B B).toLinearMap).add (c.map (inrHom B B)))
  replace cx := isCont_iff_components.1 cx
  have cH := isCont_iff_components.1 h.cont
  have sol : IsSol T Q := by
    refine ⟨h₀.1, ⟨?_, fun g g' => ?_, ?_⟩, fun g a => ?_, fun w => ?_, fun w a => ?_, fun v g => ?_⟩
    · simp [Q, show H 1 = 0 by simpa using h.mul 1 1, MatrixVectorAlgebra.dualElement_one_zero]
    · simp only [Q, t₀, ← toEl_mul_eq_gmul, MatrixVectorAlgebra.dualElement_mul, h.mul, map_mul]
    · rintro (⟨i, l⟩ | j)
      exacts [(cd (cx.1 i l) (cH.1 i l)).sub (.const _), (cd (cx.2 j) (cH.2 j)).mul (IsCont.prod _ fun i _ => cd (cx.1 i i) (cH.1 i i))]
    · simp [Q, h.unr g a, unr g (inertiaOff_anti l a), MatrixVectorAlgebra.dualElement_one_zero]
    · simp only [Q, t₀, toEl_y]
      rw [← MatrixVectorAlgebra.poly_y, ← sub_eq_iff_eq_add', ← MatrixVectorAlgebra.one_y, ← MatrixVectorAlgebra.sub_y, MatrixVectorAlgebra.du_sub_one_eq]
      by_cases a : w.1 ∈ S.primes
      · simp only [h.zero w (by simp [a]), Pi.zero_apply, inr_zero, add_zero]
        rw [h.old w a _ (tau_mem w.2), h.old w a _ (frob_mem _), MatrixVectorAlgebra.poly_inl]
        ext1
        simp [MatrixVectorAlgebra.poly_y, ey, hP.chart w, t, orderMul_add, add_orderMul]
      · simp only [hP.η_zero w a, Pi.zero_apply, inl_zero, zero_add]
        rw [MatrixVectorAlgebra.poly_inr, unr _ (tau_unr a), sub_self]
        ext1
        rw [MatrixVectorAlgebra.dualElement_y, MatrixVectorAlgebra.dualElement_y, h.new w a, MatrixVectorAlgebra.poly_y]
    · ext1
      simp [Q, hP.η_zero w fun c => a (primes_subset.2 l c), h.zero w (by simp [a])]
    · have fr := h₀.frame v g
      rw [t₀, Sol.map_x, ← el, ← toEl_map_comm, show (X g).map (inlHom B B) = .du (X g) 0 by ext <;> simp] at fr
      simp only [Q, t₀]
      rw [groupMul_assoc, ← fr]
      simp [← groupMul_assoc, ← toEl_mul_eq_gmul, MatrixVectorAlgebra.dualElement_mul, h.old v (v.2.mem S) g g.2]
  have red (a c : MatrixVectorAlgebra n B) : (toEl (.du a c)).map (fstHom B B B).toRingHom = toEl a := (toEl_map_comm _ _).symm.trans (congrArg toEl (MatrixVectorAlgebra.du_map_fst ..))
  replace red : Q.map (fstHom B B B).toRingHom = P := Sol.ext rfl rfl rfl rfl (funext fun g => (red _ _).trans (el g)) (by ext; simp [Q])
    (funext fun v => by simp only [Sol.map_j, Q, map_groupMul, red, toEl_one_eq_one, one_groupMul]; rfl)
  have small (a) : Q.co a ∈ maximalIdeal _ := fun u => by
    have := u.map (fstHom B B B).toRingHom
    rw [← Rep.sol_co_map, red, ← eP, ← f.coe_toRingHom, Rep.sol_co_map] at this
    exact Rep.universalSolution_coord_mem_maximalIdeal a (IsUnit.of_map f _ this)
  obtain ⟨φ, _, e⟩ : ∃ φ : 𝒰 O D.K n →ₐ[O] DualNumber B, IsLocalHom φ ∧ (uS O D.K n).map φ = Q := by
    have : IsLocalHom (algebraMap O (DualNumber B)) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := B)).1 a (isUnit_iff_isUnit_fst.1 u)⟩
    exact ⟨Ser.ev O Q.co, (Ser.isLocalHom_iff _).2 fun a => by rw [Ser.ev_X small]; exact small a, Sol.map_hom small⟩
  have : IsLocalHom ((fstHom O B B).comp φ) := ⟨fun a u => .of_map φ a (isUnit_iff_isUnit_fst.2 u)⟩
  have first : (fstHom O B B).comp φ = f := by rw [← Sol.hom_map f, eP, ← red, ← e]; exact (Sol.hom_map ((fstHom O B B).comp φ)).symm
  have tan : (sndHom B B).restrictScalars O ∘ₗ φ.toLinearMap ∈ Tan f (sols O n T) :=
    ⟨fun a c => by simp [← first, mul_comm], fun a m => congrArg snd (show φ a = 0 from (sols_le_ker φ).2 (e ▸ sol) m)⟩
  have sub : Q.sub c₀ n₀ = (P.map (inlHom B B)).sub c₀ n₀ := sub_eq le sol 
    ⟨h₀.1, h₀.rep, fun g a => h₀.unr g (inertiaOff_anti l a), h₀.chart, fun w a => h₀.η_zero w fun c => a (primes_subset.2 l c), h₀.frame⟩ small
    (fun a => by rw [Rep.sol_co_map, ← eP]; exact map_nonunit _ _ (Sh.RegularPoints.small f a)) rfl t₀
    (fun g => ⟨H g * X g⁻¹, by rw [map_mul, H0, zero_mul], by
      rw [Sol.map_x, ← el, ← toEl_map_comm, show (X g).map (inlHom B B) = .du (X g) 0 by ext <;> simp, ← toEl_mul_eq_gmul, MatrixVectorAlgebra.dualElement_mul]
      simp [Q, mul_assoc, X_inv]⟩) (fun v => ⟨_, M0 v (v.2.mem S), rfl⟩) sep
  refine ⟨_, tan, fun a => congrArg snd (sub_congr le φ ((inlAlgHom O B B).comp f) ‹_› ⟨fun a u => .of_map f a (isUnit_inl_iff.1 u)⟩ (by rw [e, sub, ← eP]; rfl) a),
    fun a => ?_, fun g i => by simpa [Q] using congrArg (fun P => snd ((P.x g).y i i)) e,
    fun v i => by simpa [Q] using congrArg (fun P => snd (P.η v i)) e⟩
  have loc (ψ : 𝒰 O D.K n →ₐ[O] DualNumber B) (_ : IsLocalHom ψ) : ψ (toLoc O D.K n a) = ((uS O D.K n).map ψ).toLoc.hom O a := by
    have : IsLocalHom (toLoc O D.K n) := inferInstanceAs (IsLocalHom (Ser.ev O _))
    have := RankInduction₂.FlaggedLoci.analyticLocalRing_of_isLocalHom ψ
    have := Rep.local_comp ψ (toLoc O D.K n)
    rw [Sol.map_toLoc, ← RankInduction₂.map_toLoc]
    exact AlgHom.congr_fun (Loc.hom_map (ψ.comp (toLoc O D.K n))).symm a
  have : φ (toLoc O D.K n a) = (inlAlgHom O B B).comp f (toLoc O D.K n a) := by
    rw [loc φ ‹_›, loc ((inlAlgHom O B B).comp f) ⟨fun a u => .of_map f a (isUnit_inl_iff.1 u)⟩, e]; subst eP; rfl
  exact congrArg snd this

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
