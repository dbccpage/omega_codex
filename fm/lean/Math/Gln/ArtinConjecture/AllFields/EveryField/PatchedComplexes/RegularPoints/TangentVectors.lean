import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CocycleLift
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] {P : Sol D.K n B}
open Gal.Det TrivSqZeroExt

def gp (P : Sol D.K n B) : GPt D.K n B := ⟨P.t, P.x, 1, fun v => if h : Wild v then 0 else P.η ⟨v, h⟩⟩

theorem y_cont (h : IsSol S P) (i l) : IsCont B fun g => (P.x g).y i l :=
  ((h.rep.cont (.y i l)).add (.const ((1 : Mat n B) i l))).congr fun _ => by simp [ElementCoordinate.val]

theorem exists_rep (h : IsSol S P) (t : P.t = 0) : ∃ X : D.K.G →* MatrixVectorAlgebra n B, IsCont B X ∧ (∀ g, toEl (X g) = P.x g) ∧ ∀ g, P.x g = 1 → X g = 1 := by
  have inv (j g) : tail j (P.x g⁻¹).y * tail j (P.x g).y = 1 := by rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← t, ← h.rep.mul]; simp [h.rep.one]
  have el (g) : toEl (alg (gp P) g) = P.x g := by ext <;> simp [alg, gp, mul_assoc, inv]
  exact ⟨⟨⟨alg (gp P), alg_one h.rep.one⟩, fun g g' => Eq.symm <| eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (inv j (g * g'))) (by simp only [toEl_mul_eq_gmul, el, h.rep.mul, t])⟩,
    isCont_iff_components.2 ⟨y_cont h, fun j => (h.rep.cont (.e j)).mul (IsCont.prod _ fun i _ => (y_cont h i i).comp continuous_inv)⟩, el, fun _ => alg_one (P := gp P)⟩

theorem tau_unr {w : D.K.Prime} (m : w ∉ S.primes) : tau w ∈ inertiaOff D.K.G S.set :=
  ⟨w.place, mt S.mem_primes.2 m, (isTau_tau fun c => m (c.mem S)).1.1.1⟩

variable (B S T) in
structure IsFlow [CommRing k] [Algebra B k] (X H : D.K.G → MatrixVectorAlgebra n k) (M : D.K.Prime → MatrixVectorAlgebra n k) (η : D.K.Prime → Fin (n + 1) → k) : Prop where
  mul : ∀ g h, H (g * h) = H g * X h + X g * H h
  cont : IsCont B H
  unr : ∀ g ∈ inertiaOff D.K.G T.set, H g = 0
  old : ∀ v ∈ S.primes, ∀ g ∈ Dec v, H g = M v * X g - X g * M v
  zero : ∀ w ∉ T.primes \ S.primes, η w = 0
  new : ∀ w ∉ S.primes, (H (tau w)).y = orderPolyShift 0 (η w) (X (frob w)).y

theorem exists_lgMap [CommRing k] [Algebra B k] : ∃ ι : MatrixVectorAlgebra n B →ₐ[B] MatrixVectorAlgebra n k, ∀ a, ι a = a.map (algebraMap B k) :=
  ⟨.ofLinearMap ⟨⟨MatrixVectorAlgebra.map (algebraMap B k), fun _ _ => by ext <;> simp⟩, fun c _ => by ext <;> exact (Algebra.linearMap B k).map_smul c _⟩
    (by ext <;> simp [Matrix.one_apply]) fun _ _ => by ext <;> simp [orderMul_apply, cst_zero, apply_ite (algebraMap B k)], fun _ => rfl⟩

variable [IsCNL B]

theorem IsFlow.clear [Field k] [Algebra B k] [IsFractionRing B k] {X : D.K.G → MatrixVectorAlgebra n B} {H M η} (h : IsFlow S T B (fun g => (X g).map (algebraMap B k)) H M η) :
    ∃ u : B, u ≠ 0 ∧ ∃ H' M' η', IsFlow S T B X H' M' η' ∧ ∀ g, (H' g).map (algebraMap B k) = u • H g := by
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
    fun w m => Matrix.map_injective i₀ ?_⟩, fun g => hι _ ▸ hH g⟩
  · exact IsCont.of_injective ι.toLinearMap inj ((h.cont.const_smul u).congr fun g => (hH g).symm)
  · beta_reduce
    rw [← MatrixVectorAlgebra.map_y, ← hι, hH, map_orderPolyShift]
    simp [h.new w m, orderPolyShift, hη, Finset.smul_sum]

theorem IsFlow.exists_tan [Algebra O B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (eP : (uS O D.K n).map f = P) (hP : IsSol S P) (t : P.t = 0) (l : S ≤ T)
    {X : D.K.G →* MatrixVectorAlgebra n B} (cx : IsCont B X) (el : ∀ g, toEl (X g) = P.x g) (unr : ∀ g ∈ inertiaOff D.K.G S.set, X g = 1) {H M η} (h : IsFlow S T B X H M η) :
    ∃ d ∈ Tan f (sols O n T), (∀ a, d (toLoc O D.K n a) = 0) ∧ (∀ g i, d (((uS O D.K n).x g).y i i) = (H g).y i i) ∧ ∀ v i, d ((uS O D.K n).η v i) = η v i := by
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
  refine ⟨_, tan, fun a => ?_, fun g i => by simpa [Q] using congrArg (fun P => snd ((P.x g).y i i)) e,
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

end ArtinAllFields.EF.Sh.RegularPoints
