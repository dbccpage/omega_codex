import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem transport_mem_fundamentalGroup {m B} (h : Sys m B) {J : Type} [Finite J] {a : M J} {c x : G (M J)}
    (hc : c ∈ ProfiniteFundamentalGroup a) (hx : x ∈ ProfiniteFundamentalGroup a) : tr B c c x ∈ ProfiniteFundamentalGroup a :=
  mul_mem (mul_mem hc (mem_Pi.2 ((h.bij J a a).mapsTo (mem_Pi.1 hx)))) (inv_mem hc)

private theorem transport_surjective_fundamentalGroup {m B} (h : Sys m B) {J : Type} [Finite J] {a : M J} {c x : G (M J)}
    (hc : c ∈ ProfiniteFundamentalGroup a) (hx : x ∈ ProfiniteFundamentalGroup a) : ∃ y ∈ ProfiniteFundamentalGroup a, tr B c c y = x := by
  obtain ⟨y, hy, e⟩ := (h.bij J a a).surjOn (mem_Pi.1 (mul_mem (mul_mem (inv_mem hc) hx) hc))
  exact ⟨y, mem_Pi.2 hy, by simp only [tr, e]; group⟩

private theorem forget_transport_eq_one_iff {m B} (h : Sys m B) {J L : Type} [Finite J] [Finite L] (j : L ↪ J) {a : M J}
    (c : G (M J)) {y : G (M J)} (hy : y ∈ ProfiniteFundamentalGroup a) :
    profinitePathMap (fg j) (tr B c c y) = 1 ↔ profinitePathMap (fg j) y = 1 := by
  obtain ⟨d, -, hd⟩ := h.forgetAux J L j a
  simp only [tr, map_mul, map_inv, hd y hy, conj_eq_one_iff]
  refine ⟨fun e => (h.bij L _ _).injOn (P.map (fg j) (mem_Pi.1 hy)) (P.one _) (by rw [e, map_one]),
    fun e => by rw [e, map_one]⟩

private theorem isUnit_affine_zero {g : M2} (h : IsUnit g) : IsUnit (aff g 0) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  unfold aff
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  exact h

private theorem eq_zero_of_four_mul_eq_zero {a : ProfiniteIntegerRing₂} (h : 4 * a = 0) : a = 0 := by
  funext p
  have : (4 : ℤ_[p]) * a p = 0 := congrFun h p
  exact (mul_eq_zero.1 this).resolve_left (by norm_num)

private theorem affine_sign_eq_one_of_commute (s : ℤˣ) (t : Fin 2 → ProfiniteIntegerRing₂)
    (h : ∀ (s' : ℤˣ) (t' : Fin 2 → ProfiniteIntegerRing₂), aff ((s : ℤ) • 1) (2 • t) * aff ((s' : ℤ) • 1) (2 • t') =
      aff ((s' : ℤ) • 1) (2 • t') * aff ((s : ℤ) • 1) (2 • t)) : aff ((s : ℤ) • 1) (2 • t) = 1 := by
  have key : ∀ (s' : ℤˣ) (t' : Fin 2 → ProfiniteIntegerRing₂) k, ((s' : ℤ) : ProfiniteIntegerRing₂) * (2 * t k) + 2 * t' k =
      ((s : ℤ) : ProfiniteIntegerRing₂) * (2 * t' k) + 2 * t k := by
    intro s' t' k
    have := h s' t'
    unfold aff at this
    rw [fromBlocks_multiply, fromBlocks_multiply] at this
    have h2 := congrFun (congrFun (fromBlocks_inj.1 this).2.2.1 ()) k
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
      of_apply, Pi.smul_apply] at h2
    simp only [zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h2
    exact h2
  have ht : t = 0 := by
    funext k
    have := key (-1) (fun _ => 0) k
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at this
    exact eq_zero_of_four_mul_eq_zero (by linear_combination -this)
  have hs : s = 1 := by
    rcases Int.units_eq_one_or s with e | e
    · exact e
    · have := key 1 (fun _ => 1) 0
      rw [e] at this
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at this
      have h1 : (1 : ProfiniteIntegerRing₂) = 0 := eq_zero_of_four_mul_eq_zero (by linear_combination this)
      exact absurd (congrFun h1 ⟨2, Nat.prime_two⟩) one_ne_zero
  rw [ht, hs, smul_zero, Units.val_one, one_smul]
  exact fromBlocks_one

private theorem forget_inl_forget_subtuple {K K' : Type} (j : K' ↪ K) (y : G (MM K)) :
    profinitePathMap (fg (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ K')) (profinitePathMap (fg (sb j)) y) =
      profinitePathMap (fg (Function.Embedding.inl : Fin 3 ↪ Fin 3 ⊕ K)) y := by
  rw [← profinitePathMap_comp]
  exact congrArg (fun f => profinitePathMap f y) (ContinuousMap.ext fun z => by
    induction z using Quotient.inductionOn; rfl)

private theorem isCompact_setOf_E {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (x : X K) :
    IsCompact {c | f.E x c} := by
  have hP : IsClosed (ProfiniteFundamentalGroup (f.Wm K x) : Set (G (MM K))) := Subgroup.isClosed_topologicalClosure _
  have ht : ∀ y : G (MM K), Continuous fun c => tr B c c y := fun y => by unfold tr; fun_prop
  have e : {c | f.E x c} = {_c | x.1.1 = I} ∩ ((ProfiniteFundamentalGroup (f.Wm K x) : Set (G (MM K))) ∩
      ((⋂ g ∈ ProfiniteFundamentalGroup (f.Wm K x), {c | profinitePathMap (fg .inl) (tr B c c g) = tr B f.c4 f.c4 (profinitePathMap (fg .inl) g)}) ∩
      ⋂ i, ⋂ y ∈ ProfiniteFundamentalGroup (f.Wm K x), (ProfiniteFundamentalGroup (f.Wm K x) : Set (G (MM K))) ∩
        (fun c => aff f.g0 0 * f.om x i (tr B c c y)) ⁻¹' {f.om x i y * aff f.g0 0})) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun i y hy => ⟨b, d i y hy⟩⟩,
      fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun i y hy => (d i y hy).2⟩⟩
  rw [e]
  refine IsClosed.isCompact (isClosed_const.inter (hP.inter (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq ((profinitePathMap _).continuous.comp (ht g)) continuous_const
  · refine isClosed_iInter fun i => isClosed_iInter fun y => isClosed_iInter fun hy =>
      ContinuousOn.preimage_isClosed_of_isClosed ?_ hP isClosed_singleton
    exact continuousOn_const.mul ((f.omega_compatibility K x i).1.comp (ht y).continuousOn
      fun c hc => transport_mem_fundamentalGroup f.sys hc hy)

theorem rc_e1 (l : BaseFacts) (rk : ForgetTransportLiftCompatibility) (h0 : E0) : E1 := by
  intro m B f K _ x
  refine ⟨isCompact_setOf_E f x, fun c hc => ?_⟩
  obtain ⟨hI, hcP, hov, hom⟩ := hc
  have hA := isUnit_affine_zero f.hg.1
  have hz : ∀ c' y : G (MM K), tr B c' c' y = c' * c⁻¹ * tr B c c y * (c' * c⁻¹)⁻¹ := fun c' y => by
    simp only [tr]; group
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x' hI' p hp p' hp'
    have ha : f.w p ∈ P (f.Wm K x) (f.Wm K x') := P.map _ hp
    have hb : f.w p' ∈ P (f.Wm K x) (f.Wm K x') := P.map _ hp'
    have a1 := (h0 f.toEl K x x').1 (hI.trans hI'.symm) p hp
    have b1 := (h0 f.toEl K x x').1 (hI.trans hI'.symm) p' hp'
    have ht : ∀ y, tr B (mv B c (f.w p) (f.w p')) (mv B c (f.w p) (f.w p')) y =
        f.w p' * tr B c c ((f.w p)⁻¹ * y * f.w p) * (f.w p')⁻¹ := fun y => by
      simp only [tr, mv, map_mul, map_inv]; group
    have hm : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x'), (f.w p)⁻¹ * y * f.w p ∈ ProfiniteFundamentalGroup (f.Wm K x) := fun y hy =>
      mem_Pi.2 (P.mul (P.mul (P.inv ha) (mem_Pi.1 hy)) ha)
    refine ⟨hI', mem_Pi.2 (P.mul (P.mul hb (mem_Pi.1 hcP)) (P.inv ((f.sys.bij _ _ _).mapsTo ha))),
      fun y hy => ?_, fun i y hy => ?_⟩
    · rw [ht, map_mul, map_mul, map_inv, hov _ (hm y hy), map_mul, map_mul, map_inv, a1, b1]
      simp only [inv_one, one_mul, mul_one]
    · have k4 := (rk f.toEl K x i).2.2.2 x'
      rw [ht, k4 p' hp' _ (transport_mem_fundamentalGroup f.sys hcP (hm y hy)), hom i _ (hm y hy), ← k4 p hp _ (hm y hy)]
      congr 2; group
  · intro K' _ j x' c' hs hc' ho
    obtain ⟨s, s1, s2⟩ := (h0 f.toEl K x x).2.2 K' j
    have hx : s x = x' := Subtype.ext (Prod.ext ((s1 x).1.trans hs.1.symm) ((s1 x).2.trans hs.2.symm))
    have hW : fg (sb j) (f.Wm K x) = f.Wm K' x' := by
      rw [← hx]; exact DFunLike.congr_fun s2 x
    have up : ∀ y' ∈ ProfiniteFundamentalGroup (f.Wm K' x'), ∃ y ∈ ProfiniteFundamentalGroup (f.Wm K x), profinitePathMap (fg (sb j)) y = y' := fun y' hy' => by
      rw [← hW] at hy'
      obtain ⟨y, hy, e⟩ := l.b.up _ _ (sb j) _ _ (mem_Pi.1 hy')
      exact ⟨y, mem_Pi.2 hy, e⟩
    refine ⟨hs.1.trans hI, hc', fun y' hy' => ?_, fun i y' hy' => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := up y' hy'
      rw [← ho y hy, forget_inl_forget_subtuple, forget_inl_forget_subtuple, hov y hy]
    · obtain ⟨y, hy, rfl⟩ := up y' hy'
      have k3 := (rk f.toEl K x (j i)).2.2.1 K' j x' i hs
      rw [← ho y hy, k3 _ (transport_mem_fundamentalGroup f.sys hcP hy), k3 y hy, hom _ y hy]
  · intro u
    have k1 : ∀ y, y ∈ f.R2 x u ↔ _ := (rk f.toEl K x u).1
    refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun y hy => ?_⟩
    · obtain ⟨⟨y1, y2⟩, y3⟩ := (k1 y).1 hy
      refine (k1 _).2 ⟨⟨transport_mem_fundamentalGroup f.sys hcP y1, (forget_transport_eq_one_iff f.sys _ c y1).2 y2⟩, hA.mul_left_cancel ?_⟩
      rw [hom u y y1, y3, one_mul, mul_one]
    · exact (f.sys.bij _ _ _).injOn (mem_Pi.1 ((k1 y).1 hy).1.1) (mem_Pi.1 ((k1 y').1 hy').1.1)
        (mul_left_cancel (mul_right_cancel e))
    · obtain ⟨⟨y1, y2⟩, y3⟩ := (k1 y).1 hy
      obtain ⟨z, z1, rfl⟩ := transport_surjective_fundamentalGroup f.sys hcP y1
      refine ⟨z, (k1 _).2 ⟨⟨z1, (forget_transport_eq_one_iff f.sys _ c z1).1 y2⟩, hA.mul_right_cancel ?_⟩, rfl⟩
      rw [← hom u z z1, y3, one_mul, mul_one]
  · intro c' hc'
    refine l.b.ce _ (fg .inl (f.Wm K x)) _
      (mem_Pi.2 (P.map _ (mem_Pi.1 (mul_mem hc'.2.1 (inv_mem hcP))))) fun g hg => ?_
    obtain ⟨h, hh, rfl⟩ := l.b.up _ _ .inl _ _ (mem_Pi.1 hg)
    obtain ⟨y, hy, rfl⟩ := transport_surjective_fundamentalGroup f.sys hcP (mem_Pi.2 hh)
    have e := (hc'.2.2.1 y hy).trans (hov y hy).symm
    rw [hz c' y, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at e
    exact e
  · intro u c' hc' hpu
    obtain ⟨k1, k2, -⟩ := rk f.toEl K x u
    refine (k1 _).2 ⟨hpu, ?_⟩
    have hcm : ∀ h ∈ ProfiniteFundamentalGroup (f.Wm K x),
        f.om x u (c' * c⁻¹) * f.om x u h = f.om x u h * f.om x u (c' * c⁻¹) := fun h hh => by
      obtain ⟨y, hy, rfl⟩ := transport_surjective_fundamentalGroup f.sys hcP hh
      have e := hA.mul_left_cancel ((hc'.2.2.2 u y hy).trans (hom u y hy).symm)
      rw [← (f.omega_compatibility K x u).2 _ hpu.1 _ hh, ← e,
        ← (f.omega_compatibility K x u).2 _ (transport_mem_fundamentalGroup f.sys hc'.2.1 hy) _ hpu.1, hz c' y, inv_mul_cancel_right]
    obtain ⟨s, t, e⟩ := k2.subset ⟨_, hpu, rfl⟩
    rw [e] at hcm ⊢
    refine affine_sign_eq_one_of_commute s t fun s' t' => ?_
    obtain ⟨h, hh, e'⟩ := k2.superset ⟨s', t', rfl⟩
    rw [← e']
    exact hcm h hh.1

end R
end PadicSections.GrothendieckTeichmullerTheory
