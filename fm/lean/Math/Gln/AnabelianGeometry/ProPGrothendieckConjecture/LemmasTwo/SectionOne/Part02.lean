import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.RigidityLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative PadicInt
open ProPGrothendieck.AbsoluteGenusZero (SameCuspClass IsCuspTransversal IsCuspCharacter gn dv ps)
open scoped Classical
theorem padicLine_mul_mem_of_isClosed {D : Type} [Group D] (H : Subgroup D) : ∀ (n : ℕ) (w : Fin n → D) (i : Fin n), (List.ofFn w).prod ∈ H → (∀ j ≠ i, w j ∈ H) → w i ∈ H
  | 0, _, i, _, _ => i.elim0
  | n + 1, w, i, a, b => by
    rw [List.ofFn_succ, List.prod_cons] at a
    induction i using Fin.cases with
    | zero => exact (H.mul_mem_cancel_right (list_prod_mem (List.forall_mem_ofFn_iff.2 fun j => b _ j.succ_ne_zero))).1 a
    | succ i => exact padicLine_mul_mem_of_isClosed H n (fun j => w j.succ) i ((H.mul_mem_cancel_left (b 0 i.succ_ne_zero.symm)).1 a) fun j o => b _ ((Fin.succ_injective n).ne o)
variable {p : ℕ} [Fact p.Prime]
theorem ofAdd_mul_mem_of_isClosed {D : Type} [Group D] [TopologicalSpace D] {H : Subgroup D} (k : IsClosed (H : Set D)) (c : Multiplicative ℤ_[p] →ₜ* D) {s : ℤ_[p]} (m : c (ofAdd s) ∈ H) (t : ℤ_[p]) : c (ofAdd (t * s)) ∈ H := by
  refine denseRange_natCast.induction_on (p := fun t => c (ofAdd (t * s)) ∈ H) t (k.preimage (c.continuous.comp (continuous_mul_const s : Continuous fun t : ℤ_[p] => t * s))) fun n => ?_
  rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  exact pow_mem m n
theorem padicInt_hom_apply_eq_mul (φ : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]) (c : Continuous φ) (t : ℤ_[p]) : (φ (ofAdd t)).toAdd = t * (φ (ofAdd 1)).toAdd := by
  refine denseRange_natCast.induction_on (p := fun t => (φ (ofAdd t)).toAdd = t * (φ (ofAdd 1)).toAdd) t (isClosed_eq c (continuous_mul_const _)) fun n => ?_
  rw [← nsmul_eq_mul, ← toAdd_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem exists_transversal_containing_family {r : ℕ} {P J : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} (g : AbsoluteGenusZero.IsGenusZeroSubgroup S O) (a : J → AbsoluteGenusZero.Cusp₂ S) (h : ∀ j j', SameCuspClass O (a j) (a j') → j = j') : ∃ T, IsCuspTransversal O T ∧ ∀ j, a j ∈ T := by
  obtain ⟨-, T, -, t, -⟩ := g
  have : ∀ b, ∃ b', SameCuspClass O b' b ∧ ∀ j, SameCuspClass O (a j) b → b' = a j := fun b => (em (∃ j, SameCuspClass O (a j) b)).elim (fun ⟨j, q⟩ => ⟨a j, q, fun j' q' => congrArg a (h _ _ (q.trans q'.symm))⟩) fun o => ⟨b, .rfl, fun j q => (o ⟨j, q⟩).elim⟩
  choose φ f1 f2 using this
  refine ⟨T.image φ, fun x => ?_, fun j => ?_⟩
  · obtain ⟨b, ⟨m, q⟩, u⟩ := t x
    refine ⟨φ b, ⟨Finset.mem_image_of_mem _ m, q.trans (f1 b).symm⟩, fun y ⟨m', q'⟩ => ?_⟩
    obtain ⟨b', mb, rfl⟩ := Finset.mem_image.1 m'
    rw [u b' ⟨mb, q'.trans (f1 b')⟩]
  · obtain ⟨b, ⟨m, q⟩, -⟩ := t (a j)
    exact Finset.mem_image.2 ⟨b, m, f2 b j q⟩
theorem nodeOnCompletedLayer_holds : NodeOnCompletedLayer := by
  rintro p _ n P _ _ _ S l D _ _ _ Y O ⟨ly, io, ga, sep, c, o, co, yc, yo⟩
  obtain ⟨G, K, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P S O ly
  obtain ⟨T, t, mT⟩ := exists_transversal_containing_family G Y.a sep
  obtain ⟨o', ⟨mo, oo⟩, -⟩ := t o
  obtain ⟨e, ψ, s, ea, eo⟩ : ∃ e ψ, IsCuspCharacter O e ψ ∧ (∀ j, e (Y.a j) = (if j = 0 then 1 else 0) - if j = 1 then 1 else 0) ∧ e o = -1 := by
    have a := K.ps (Y.a 0) (Y.a 1)
    have b := K.ps c o
    have q : ∀ j j', SameCuspClass O (Y.a j) (Y.a j') ↔ j = j' := fun j j' => ⟨sep j j', fun e => e ▸ .rfl⟩
    exact ⟨fun x => dv O (Y.a 0) (Y.a 1) x + dv O c o x, fun y => ps O (Y.a 0) (Y.a 1) y + ps O c o y, ⟨a.1.add b.1, fun x u y v => by simp only [a.2.1 x u y v, b.2.1 x u y v, add_add_add_comm],
      fun x => by simp only [a.2.2, b.2.2]⟩, fun j => by simp [dv, q, mt SameCuspClass.symm (yc j), mt SameCuspClass.symm (yo j)], by simp [dv, yo 0, yo 1, mt SameCuspClass.symm co, SameCuspClass.rfl]⟩
  have nd : ¬ (p : ℤ_[p]) ^ 1 ∣ 1 := fun h => by simpa using (norm_lt_one_iff_dvd (1 : ℤ_[p])).2 (pow_one (p : ℤ_[p]) ▸ h)
  obtain ⟨θ, pr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ 1)
  obtain ⟨Φ, fc, fm, f0⟩ := AbsoluteGenusZero.exists_shift_cocycle_with_values (K.free T t o' mo) s.1 s.2.1 1 fun z => if z.1 = Y.a 0 then 1 else 0
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp Coe.ringHom
  have ic : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  obtain ⟨f, hf⟩ : ∃ f : P → ℂ_[p], f = fun z => ∑ i, ι (Φ z i) * θ ^ i.val := ⟨_, rfl⟩
  have z : ∀ z ∈ T.erase o', f (gn O z) = if z = Y.a 0 then 1 else 0 := fun z v => by simp [hf, f0 ⟨z, v⟩, apply_ite ι]
  have g : ∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + θ ^ (ψ y).appr 1 * f z := fun y u z v => by
    simp only [hf, fm y u z v, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← AbsoluteGenusZero.pow_toZModPow_val_eq_pow_appr pr.pow_eq_one le_rfl]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (toZModPow _ (ψ y))) _ _ fun i => ?_).symm
    rw [Equiv.coe_addRight, add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ pr.pow_eq_one, pow_add θ]; ring
  have cf : ContinuousOn f O := hf ▸ continuousOn_finsetSum _ fun i _ => (ic.comp_continuousOn (fc i)).mul continuousOn_const
  obtain ⟨h1, h2, h3, -⟩ := (AbsoluteGenusZero.lm_hs K s t pr cf g fun w u v => (z w (Finset.mem_erase.2 ⟨fun q => nd (by rw [q, ← K.cls s oo, eo] at v; exact dvd_neg.1 v), u⟩)).trans
    (if_neg fun q : w = Y.a 0 => nd (by simpa [q, ea] using v))).1 _ rfl
  have f1 : f 1 = 0 := by simpa using h2 1 ⟨O.one_mem, s.one ▸ dvd_zero _⟩ 1 ⟨O.one_mem, s.one ▸ dvd_zero _⟩
  have za : ∀ j, f (Y.i (Y.T.c (Y.z.succAbove j) (ofAdd Y.u.1))) = if j = 0 then 1 else 0 := fun j => by
    rw [← ga, z (Y.a j) (Finset.mem_erase.2 ⟨fun q => yo j (q ▸ oo), mT j⟩)]
    exact if_congr ⟨fun q => sep _ _ (q ▸ .rfl), congrArg _⟩ rfl rfl
  let N : OpenSubgroup P := ⟨⟨⟨⟨{z | z ∈ O ∧ (p : ℤ_[p]) ^ 1 ∣ ψ z}, fun u v => ⟨mul_mem u.1 v.1, s.2.1 _ u.1 _ v.1 ▸ dvd_add u.2 v.2⟩⟩, O.one_mem, s.one ▸ dvd_zero _⟩, fun u => ⟨inv_mem u.1, s.inv u.1 ▸ dvd_neg.2 u.2⟩⟩,
    s.1.isOpen_inter_preimage (t := {t | (p : ℤ_[p]) ^ 1 ∣ t}) G.1 (by simp only [pow_one, ← norm_lt_one_iff_dvd]; exact isOpen_lt continuous_norm continuous_const)⟩
  let χ : D →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (ψ (Y.i d))) fun x y => congrArg ofAdd ((congrArg ψ (map_mul Y.i x y)).trans (s.2.1 _ (io x) _ (io y)))
  have cχ : Continuous χ := s.1.comp_continuous Y.i.continuous io
  have y0 : ψ (Y.i (Y.T.c Y.z (ofAdd 1))) = 0 := by
    have a := congrArg (fun x => Y.u.1 * toAdd x) (AbsoluteGenusZero.l0_map Y.T χ)
    have b : ∀ j, Y.u.1 * toAdd (χ (Y.T.c (Y.z.succAbove j) (ofAdd 1))) = e (Y.a j) := fun j =>
      (padicInt_hom_apply_eq_mul (χ.comp (Y.T.c _).toMonoidHom) (cχ.comp (Y.T.c _).continuous) _).symm.trans ((congrArg ψ (ga j).symm).trans (s.2.2 _))
    simp only [List.prod_ofFn, Fin.prod_univ_succAbove _ Y.z, toAdd_mul, toAdd_prod, mul_add, Finset.mul_sum, b, ea, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, add_zero, toAdd_one, mul_zero] at a
    exact (Units.mul_right_eq_zero _).1 a
  refine ⟨N, ⟨_, io _, y0 ▸ dvd_zero _⟩, rfl, fun x => f x, ⟨h1.comp_continuous continuous_subtype_val fun x => x.2, fun x y => h2 _ x.2 _ y.2, ?_⟩, fun w => ?_⟩
  · rintro ⟨x, m⟩ ⟨_, rfl | ⟨i, q, rfl⟩, a⟩
    · exact (congrArg f a).trans f1
    · obtain ⟨τ, rfl⟩ := a
      exact h3 ⟨_, i, q, fun _ => rfl⟩ τ.toAdd m
  let H : Subgroup D := ⟨⟨⟨{d | f (Y.i d) = 0}, fun {x y} (u : f _ = 0) (v : f _ = 0) => show f _ = 0 by rw [map_mul, g _ (io x) _ (io y), u, v, mul_zero, add_zero]⟩, (congrArg f (map_one Y.i)).trans f1⟩, fun {x} (u : f _ = 0) => by
    have := g _ (io x⁻¹) _ (io x)
    rw [← map_mul, inv_mul_cancel, map_one, f1, u, mul_zero, add_zero] at this
    exact this.symm⟩
  have k : IsClosed (H : Set D) := isClosed_eq (cf.comp_continuous Y.i.continuous io) continuous_const
  have := ofAdd_mul_mem_of_isClosed k _ (padicLine_mul_mem_of_isClosed H _ (fun i => Y.T.c i (ofAdd 1)) (Y.z.succAbove 0) (Set.mem_of_eq_of_mem (AbsoluteGenusZero.l0_map Y.T (.id D)) H.one_mem) fun j q => by
    rcases Fin.eq_self_or_eq_succAbove Y.z j with rfl | ⟨j, rfl⟩
    · exact w
    · simpa using ofAdd_mul_mem_of_isClosed k _ (show _ ∈ H from (za j).trans (if_neg (mt (congrArg _) q))) (Y.u⁻¹).1) Y.u.1
  rw [mul_one] at this
  exact one_ne_zero ((za 0).symm.trans this)
end ProPGrothendieck.MotivicMarkedExtensions
