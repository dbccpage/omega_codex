import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.WildPlaces.LocalCohomologyVanishing
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.WildLocalCohomology
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {A R R' ι : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] {w : ι → ℕ}

theorem mul_top (inj : Injective w) {m} {x y : Matrix ι ι R} (a : ∀ i k, w k < w i → x i k = 0) (b : ∀ i k, w k < w i + m → y i k = 0) {i k} (le : w k ≤ w i + m) :
    (x * y) i k = x i i * y i k ∧ (y * x) i k = y i k * x k k := by
  constructor <;> rw [Matrix.mul_apply]
  · refine Fintype.sum_eq_single i fun j ne => ?_
    obtain l | l := (inj.ne ne).lt_or_gt
    exacts [by rw [a i j l, zero_mul], by rw [b j k (by omega), mul_zero]]
  · refine Fintype.sum_eq_single k fun j ne => ?_
    obtain l | l := (inj.ne ne).lt_or_gt
    exacts [by rw [b i j (by omega), zero_mul], by rw [a j k l, mul_zero]]

def ratio (α β : Dec v →* R) : Dec v →* R := ⟨⟨fun g => α g * β g⁻¹, by simp⟩, fun _ _ => by simp only [mul_inv_rev, map_mul]; ring⟩

theorem Van.two [IsCNL A] {α β : Dec v →* R} {I : Ideal R} (H : Van A I (ratio α β)) (e : Dec v → Dec v → R) (cb : IsCont A β) (ce : IsCont A (uncurry e)) (m : ∀ g h, e g h ∈ I)
    (z : ∀ g h l, e (g * h) l + e g h * β l = α g * e h l + e g (h * l)) :
    ∃ u : Dec v → R, IsCont A u ∧ (∀ g, u g ∈ I) ∧ ∀ g h, e g h = α g * u h - u (g * h) + u g * β h := by
  have o g : β g⁻¹ * β g = 1 := by simp [← map_mul]
  obtain ⟨u, cu, hu⟩ := H (fun g h => ⟨β (g * h)⁻¹ * e g h, I.mul_mem_left _ (m g h)⟩)
    (.of_injective (I.subtype.restrictScalars A) Subtype.val_injective ((cb.comp continuous_mul.inv).mul ce)) fun g h l => by
      ext; simp [ratio]; linear_combination β g⁻¹ * β h⁻¹ * (β l⁻¹ * z g h l - e g h * o l)
  refine ⟨fun g => β g * u g, cb.mul (cu.map (I.subtype.restrictScalars A)), fun g => I.mul_mem_left _ (u g).2, fun g h => ?_⟩
  have : β (g * h)⁻¹ * e g h = α g * β g⁻¹ * u h - u (g * h) + u g := congrArg Subtype.val (hu g h)
  linear_combination (norm := (simp only [map_mul]; ring)) β (g * h) * this - e g h * o (g * h) + α g * β h * u h * o g

variable [IsCNL A] {π : R →+* R'} (su : Surjective π)
include su

theorem exists_tri (inj : Injective w) (ρ : Dec v → Matrix ι ι R') (δ : ι → Dec v →* R) (mul : ∀ g h, ρ (g * h) = ρ g * ρ h) (tri : ∀ g i k, w k < w i → ρ g i k = 0)
    (co : ∀ i k, ∃ x : Dec v → R, (∀ g, π (x g) = ρ g i k) ∧ IsCont A x) (cd : ∀ i, IsCont A (δ i)) (red : ∀ g i, π (δ i g) = ρ g i i)
    (H : ∀ i k, i ≠ k → Van A (RingHom.ker π) (ratio (δ i) (δ k))) (m : ℕ) :
    ∃ c : Dec v → Matrix ι ι R, (∀ i k, IsCont A (c · i k)) ∧ (∀ g i k, π (c g i k) = ρ g i k) ∧ (∀ g i k, w k < w i → c g i k = 0) ∧ (∀ g i, c g i i = δ i g) ∧
      ∀ g h i k, w k < w i + m → (c g * c h - c (g * h)) i k = 0 := by
  induction m with
  | zero =>
    choose x hx cx using co
    let c g : Matrix ι ι R := .of fun i k => if w k < w i then 0 else if i = k then δ i g else x i k g
    have t g i k (l : w k < w i) : c g i k = 0 := if_pos l
    refine ⟨c, fun i k => ?_, fun g i k => ?_, t, by simp [c], fun g h i k l => by simp [(mul_top (m := 0) inj (t g) (t h) l.le).1, t _ i k l]⟩ <;>
      simp only [c, Matrix.of_apply] <;> split_ifs with a b
    exacts [.const _, cd i, cx i k, by rw [map_zero, tri g i k a], by rw [red, b], hx ..]
  | succ m ih =>
    obtain ⟨c, cc, r, t, d, z⟩ := ih
    have ex i k : ∃ u : Dec v → R, IsCont A u ∧ (∀ g, π (u g) = 0) ∧ (w k < w i + m ∨ i = k → ∀ g, u g = 0) ∧
        (w k ≤ w i + m → ∀ g h, (c g * c h - c (g * h)) i k = δ i g * u h - u (g * h) + u g * δ k h) := by
      obtain rfl | ne := eq_or_ne i k
      · exact ⟨0, .const _, by simp, by simp, fun _ g h => by simp [(mul_top (m := 0) (i := i) inj (t g) (t h) le_rfl).1, d]⟩
      obtain e | e := ne_or_eq (w k) (w i + m)
      · exact ⟨0, .const _, by simp, by simp, fun _ g h => by rw [z g h i k (by omega)]; simp⟩
      obtain ⟨u, a, b, q⟩ := (H i k ne).two (fun g h => (c g * c h - c (g * h)) i k) (cd k)
        (.sub (.sum .univ fun j _ => ((cc i j).comp continuous_fst).mul ((cc j k).comp continuous_snd)) ((cc i k).comp continuous_mul))
        (by simp [Matrix.mul_apply, r, mul]) fun g h l => by
          rw [← d, ← d, ← (mul_top inj (t g) (z h l) e.le).1, ← (mul_top inj (t l) (z g h) e.le).2]
          simp only [mul_sub, sub_mul, mul_assoc, Matrix.sub_apply]; ring
      exact ⟨u, a, b, by simp [e, ne], fun _ => q⟩
    choose u cu ru zu hu using ex
    obtain ⟨U, hU⟩ : ∃ U : Dec v → Matrix ι ι R, ∀ g i k, U g i k = u i k g := ⟨fun g => .of (u · · g), fun _ _ _ => rfl⟩
    have zU g i k (l : w k < w i + m) : U g i k = 0 := by rw [hU, zu i k (.inl l)]
    have t' g i k (l : w k < w i) : (c g - U g) i k = 0 := by simp [t g i k l, zU g i k (by omega)]
    have d' g i : (c g - U g) i i = δ i g := by simp [hU, zu, d]
    refine ⟨fun g => c g - U g, fun i k => ((cc i k).sub (cu i k)).congr (by simp [hU]), by simp [hU, r, ru], t', d', fun g h i k l => ?_⟩
    replace l : w k ≤ w i + m := by omega
    have q := hu i k l g h
    rw [mul_sub, sub_mul]
    simp only [Matrix.sub_apply] at q ⊢
    rw [(mul_top inj (t' g) (zU h) l).1, (mul_top inj (t h) (zU g) l).2, d', d, hU, hU, hU]
    linear_combination q

theorem exists_wild [ResFin p A] [IsLocalRing R] [IsArtinianRing R] [IsLocalRing R'] {b : Base F} {S} {f : 𝒴 n b S →+* R'} {t : Fin n → R} {κ : F.Prime → El n R}
    (nil : IsNilpotent (p : R)) (rg : f.range ≤ (π.comp (algebraMap A R)).range) (hκ : ∀ w ∈ b.null, (κ w).y = 1)
    (hv : Wild v) (ne : (pt ((residue R').comp f)).Distinct v) {d} (l : IsLocal b S A t κ v d 0)
    (e : ∀ g ∈ Dec v, (∀ i, π ((d g).y i i) = (pt f).δ v i g) ∧ π ∘ (d g).e = ((pt f).loc v g).e) :
    ∃ c, IsLocal b S A t κ v c 0 ∧ Reduces π (pt f) v c 0 ∧ ∀ g ∈ Dec v, (∀ i, (c g).y i i = (d g).y i i) ∧ (c g).e = (d g).e := by
  let _ := f.toAlgebra
  let _ := (π.comp (algebraMap A R)).toAlgebra
  have L := isLift_pt f
  have td (g : Dec v) := l.tri hv g g.2
  let δ i : Dec v →* R := ⟨⟨fun g => (d g).y i i, by simp [l.one]⟩, fun g h => by
    simpa [b.carry_y hκ, (triangularAlgebraMul_mem_triangular t (td g) (td h)).2] using congrArg (·.y i i) (l.mul g g.2 h h.2)⟩
  have red (g : Dec v) i : π (δ i g) = (pt f).δ v i g := (e g g.2).1 i
  obtain ⟨w, inj, lt, out⟩ : ∃ w : Fin (n + 1) → ℕ, Injective w ∧ (∀ i, w i < n + 1) ∧ ∀ i k, w k < w i ↔ Out (up v) i k := by
    cases up v
    exacts [⟨_, Fin.val_injective.comp Fin.rev_injective, fun i => i.rev.2, fun _ _ => Fin.rev_lt_rev⟩, ⟨_, Fin.val_injective, Fin.isLt, fun _ _ => .rfl⟩]
  have mul (g h : Dec v) : ((pt f).loc v (g * h)).y = ((pt f).loc v g).y * ((pt f).loc v h).y := by
    rw [← triangularAlgebraMul_eq_mul_of_triangular (pt f).t (L.tri v hv g g.2) (L.tri v hv h h.2)]
    simpa only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, L.mul_y] using congrArg El.y ((L.uni v).uconj_gmul_distrib (pt f).t ((pt f).x g) ((pt f).x h))
  have co i k : IsCont A fun g : Dec v => ((pt f).loc v g).y i k := by
    simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, orderMul_apply]
    exact .sum _ fun _ _ => ((IsCont.const _).mul (.sum _ fun _ _ => (IsCont.const _).mul (LiftSmoothness.cont_mono (p := p) ((L.cont_y _ _).comp continuous_subtype_val) rg))).mul (.const _)
  have H i k (h : i ≠ k) : Van A (RingHom.ker π) (ratio (δ i) (δ k)) := by
    obtain ⟨g, m, ne⟩ := ne h
    lift g to Dec v using m
    refine van (χ := ratio (δ i) (δ k)) nil.not_isUnit ((l.cont_y i i).mul ((l.cont_y k k).comp continuous_inv)) (fun g => ?_) (g₀ := g) ?_
    · refine (rg ⟨(universalLift n b S).δ v i g * (universalLift n b S).δ v k g⁻¹, rfl⟩).imp fun a (h : π _ = _) u => (u.map π).ne_zero ?_
      simp [ratio, red, h, pt]
    · refine isUnit_of_dvd_unit (y := δ i g - δ k g) ⟨δ k g, by simp [ratio, sub_mul, mul_assoc, ← map_mul]⟩
        (su.isLocalHom.1 _ ((residue_ne_zero_iff_isUnit _).1 ?_))
      simpa only [map_sub, red, sub_ne_zero, pt_comp, GPt.δ_map] using ne
  have sec {y : Dec v → R'} (h : IsCont A y) : ∃ x : Dec v → R, (∀ g, π (x g) = y g) ∧ IsCont A x := by
    obtain ⟨s, h⟩ := LiftSmoothness.exists_section (⟨π, fun _ => rfl⟩ : R →ₐ[A] R').toLinearMap su h
    exact ⟨fun g => s (y g), h⟩
  obtain ⟨c, cc, r, tc, dc, mc⟩ := exists_tri (A := A) (v := v) su inj (fun g : Dec v => ((pt f).loc v g.1).y) δ (by simpa only [Subgroup.coe_mul] using mul)
    (fun g i k h => L.tri v hv g.1 g.2 i k ((out i k).1 h)) (fun i k => sec (co i k)) (fun i => l.cont_y i i) (by simpa only [GPt.δ] using red) H (n + 1)
  obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right c
  replace tc g (m : g ∈ Dec v) : c g ∈ tri n R (up v) := fun i k h => tc ⟨g, m⟩ i k ((out i k).2 h)
  replace dc g (m : g ∈ Dec v) i : c g i i = (d g).y i i := dc ⟨g, m⟩ i
  replace mc g (x : g ∈ Dec v) h (y : h ∈ Dec v) : triangularAlgebraMul t (c g) (c h) = c (g * h) := (triangularAlgebraMul_eq_mul_of_triangular t (tc g x) (tc h y)).trans
    (Matrix.ext fun i k => sub_eq_zero.1 (mc ⟨g, x⟩ ⟨h, y⟩ i k (Nat.lt_add_left _ (lt k))))
  have one : c 1 = 1 := by
    have u : IsUnit (Ot.of t (c 1)) := by
      rw [Ot.isUnit_iff, Matrix.det_eq_sign_charpoly_coeff, charpoly_tri t (tc 1 (one_mem _)), Polynomial.coeff_zero_prod]
      simp [dc 1 (one_mem _), l.one]
    exact u.mul_eq_left.1 ((mc 1 (one_mem _) 1 (one_mem _)).trans (congrArg c (one_mul 1)))
  refine ⟨fun g => ⟨c g, (d g).e⟩, ⟨by rw [one, l.one]; rfl, fun g x h y => ?_, cc, l.cont_e, fun h => (h ⟨S.isLevel.2 hv, .inl hv⟩).elim, fun _ => tc,
    fun _ g m => by simpa only [dc g m.1] using l.tors hv g m, fun m => ((b.shallow v m).1 hv).elim, fun h => (h.1.not_wild hv).elim, fun _ => rfl⟩,
    ⟨by rw [L.η_zero v fun h => h.1.1.not_wild hv]; ext; simp, fun g m => congrArg₂ El.mk (Matrix.ext (r ⟨g, m⟩)) (e g m).2⟩, fun g m => ⟨dc g m, rfl⟩⟩
  have mi {g} (m : g ∈ Dec v) j : minor t j (c g) = minor t j (d g).y := by simp only [minor_tri t (tc g m), minor_tri t (l.tri hv g m), dc g m]
  rw [groupLaw₂, groupLaw₂, El.mk.injEq]
  refine ⟨by simp [b.carry_y hκ, mc g x h y], ?_⟩
  simpa only [groupLaw₂, b.carry_y hκ, defect_one, mi x, mi y, mi (mul_mem x y), defect_tri t (tc g x) (tc h y), defect_tri t (l.tri hv g x) (l.tri hv h y)] using
    congrArg El.e (l.mul g x h y)

end ArtinAllFields.GaloisLifts.LiftingRing.WildLocalCohomology
