import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.InvariantForms
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.OpenNeighbourhoods
import Gln.GaussianModel.Ramanujan.Lattice.FiniteTypeDescent

noncomputable section

namespace ArthurParameters.Ambient.Locus

open RamanujanBound

open ArthurParameters.Ambient.Pair Filter RamanujanBound.Affine
open scoped MatrixGroups

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b j : ℕ} {𝒯 : Kind F k n} {Γ : Subgroup SL(n, F.K)} (Z : Locus 𝒯 Γ a b)
  {c s : Z.X.A} {m m' : Marked 𝒯} {z : Pair 𝒯}

theorem exists_normal (h : c ∈ Z.X.deg Z.H) (ne : Z.val c m ≠ 0) : ∃ m', m'.pair = m.pair ∧ Z.val c m' = 1 := by
  obtain ⟨m', u, s, e⟩ := m.exists_rescale (inv_ne_zero ne) (mul_pos Z.pos Z.ample.1.pos)
  exact ⟨m', s.pair, by simp [s.eq (Z.isForm (j := 1) (by simpa)).1 trivial, e, ne]⟩

theorem val_eq_normal (h : c ∈ Z.X.deg Z.H) (e : m.pair = m'.pair) (one : Z.val c m' = 1) (d : s ∈ Z.X.deg (j • Z.H)) :
    Z.val s m = Z.val c m ^ j * Z.val s m' := by
  obtain ⟨u, v, s⟩ := Marked.exists_scales e
  rw [s.eq (Z.isForm d).1 trivial, s.eq (Z.isForm (f := c) (j := 1) (by simpa)).1 trivial, one]; ring

theorem pt_eq_of_val (e : ∀ f, Z.val f m = Z.val f m') : Z.unif.pt m.pair = Z.unif.pt m'.pair :=
  Variety.Point.ext_forms fun s => by rw [Z.mem_pt m s.mem, Z.mem_pt m' s.mem, e]

theorem homogenise (h : c ∈ Z.X.deg Z.H) (f : Z.X.A) : ∀ᶠ j : ℕ in atTop, ∃ s ∈ Z.X.deg (j • Z.H), ∀ x : Z.X.A →ₐ[k] k, x c = 1 → x s = x f := by
  induction f using Z.X.O.induction with
  | add _ _ p q => exact (p.and q).mono fun _ ⟨⟨_, p, e⟩, _, q, e'⟩ => ⟨_, add_mem p q, fun x o => by simp [e x o, e' x o]⟩
  | mem g f m =>
    obtain rfl | z := eq_or_ne f 0
    · exact .of_forall fun _ => ⟨0, by simp⟩
    obtain ⟨i, rfl : g = _⟩ := Z.exists_deg ⟨g, f, m⟩ z
    filter_upwards [eventually_ge_atTop i] with j l
    exact ⟨_, Z.X.mul_mem (Z.X.pow_mem h (j - i)) m (by simp [← add_smul, l]), by simp +contextual⟩

variable [IsSmallLattice Γ]

theorem reflect {A : Affine k F.p S} {m : S → Marked 𝒯} (r : ∀ f, Z.val f ∘ m ∈ A.ring) (near : ∀ s ∈ A.pts, z.Near (m s).pair) :
    Pairs A fun s => (m s).pair := by
  have closed (B) : A.Closed {s | (m s).pair.LiesOnComponent B} := fun s p n => by
    by_cases o : z.LiesOnComponent B
    case neg => exact ⟨1, one_mem _, one_ne_zero, fun t p h => (o ((near t p).between h)).elim⟩
    obtain ⟨f, -, x, y⟩ := Variety.exists_chart (x := Z.unif.pt (m s).pair) (Z.unif.isClosed_image (A := B.scale 1) (B := B)).isOpen_compl fun h => by
      obtain ⟨γ, h⟩ := (Z.unif.pt_mem_image le_rfl).1 h
      rw [eq_one_of_on γ.2 ((near s p).between (on_top _)) o (on_top _) h, one_smul] at h
      exact n h
    exact ⟨_, r f.val, mt (Z.mem_pt _ f.mem).2 x, fun t _ h => (Z.mem_pt _ f.mem).1 (by_contra fun n => y n (subset_closure ⟨_, h, rfl⟩))⟩
  have key (B) : Pairs (closed B).sub fun s => (m s).pair := by
    obtain ⟨ι, _, c, h⟩ := exists_embeds (𝒯 := 𝒯) Z.ample.1 Z.ample.2 B
    refine h.reflect (fun _ => And.right) fun s p => ?_
    obtain ⟨⟨j, ne⟩, d, e⟩ := And.intro (h.ne p.2) (Nat.exists_eq_add_one.2 Z.pos)
    refine ⟨(c j ^ d) ∘ m, pow_ne_zero _ ne, fun i => ?_⟩
    obtain ⟨x, g, w, v⟩ := (IsForm.eventually_modular Γ (a := Z.d * a) (b := Z.d * b) 
      ((((h.isForm j).pow d).mul (h.isForm i)).of_eq (by rw [e]; ring) (by rw [e]; ring))
      (by nlinarith [Z.ample.1]) (by nlinarith [Z.ample.2])).exists
    obtain ⟨y, f, -, u⟩ := Z.exists_val (pow_pos F.p_pos x) w.of_eq w.2
    exact of_pow _ (e := x + y) ⟨_, r f, fun s _ o => by simp [u, v _ o, pow_add, pow_mul]⟩
  have cover (s) (p : s ∈ A.pts) : ∃ B ∈ z.finite_on.toFinset, (m s).pair.LiesOnComponent B := ⟨_, z.finite_on.mem_toFinset.2 ((near s p).between (on_top _)), on_top _⟩
  exact ⟨spanned_of_closed closed cover (fun _ => level_lower _) fun B => (key B).1, spanned_of_closed closed cover (fun _ => level_upper _) fun B => (key B).2⟩

theorem exists_chart (z : Pair 𝒯) (h : Z.X.Form) (ne : h.val ∉ (Z.unif.pt z).ideal) :
    ∃ U : Z.Chart, h.val ∣ U.f ∧ U.centre = z ∧ ∃ x, U.pair x = z := by
  have _ := F.charP_closed k
  have : Nonempty (Marked 𝒯) := ⟨z.mark⟩
  let ev (m) := (Pi.evalAlgHom k _ m).comp Z.val
  obtain ⟨c, hc, o⟩ := Z.generated (Z.unif.pt z)
  obtain ⟨m₀, rfl : _ = z, one⟩ := Z.exists_normal hc (mt (Z.mem_pt z.mark hc).2 o)
  obtain ⟨U, o, u⟩ := Z.unif.exists_open m₀.pair
  obtain ⟨s, -, ns, le⟩ := Variety.exists_chart o ((u _).2 ⟨1, by simpa using Near.refl m₀.pair⟩)
  let A := slice k F.p c s.val
  have p₀ : ev m₀ ∈ A.pts := mem_slice.2 ⟨one, mt (Z.mem_pt _ s.mem).2 ns⟩
  have (x) (p : x ∈ A.pts) : ∃ m, (∀ f, Z.val f m = x f) ∧ m₀.pair.Near m.pair := by
    obtain ⟨m, e⟩ := Z.exists_marked x ⟨c, hc, by simp [(mem_slice.1 p).1]⟩
    obtain ⟨γ, n⟩ := (u m.pair).1 (le (mt (Z.mem_pt _ s.mem).1 (e _ ▸ p.2)))
    exact ⟨γ.1 • m, fun f => (Z.val_smul f _ γ.2 m).trans (e f), n⟩
  choose! M val near using this
  have r := Z.reflect (fun f => A.congr (eval_mem_slice f) fun x p => (val x p f).symm) near
  have low (x) (p : x ∈ A.pts) : ((m₀.pair.top.scale 1).extend k) ≤ (M x).pair.lower :=
    ((on_top _).mono (Lat.scale_le_scale.2 (between_iff.1 (near x p)).2) le_rfl).1
  obtain ⟨d₁, r₁, n₁, e₁⟩ := r.1.exists_digits (fun _ => level_lower _) low p₀
  obtain ⟨d₂, r₂, n₂, e₂⟩ := r.2.exists_digits (fun _ => level_upper _) (fun x p => (low x p).trans (Pair.le _)) p₀
  obtain ⟨N, ⟨t₁, w₁, f₁, e₁⟩, t₂, w₂, f₂, e₂⟩ := (e₁.and e₂).exists
  obtain ⟨D, f, hf, nf, dh, ds, good⟩ : ∃ (D : ℕ) (f : _), f ∈ Z.X.deg (D • Z.H) ∧ ev m₀ f ≠ 0 ∧ h.val ∣ f ∧ s.val ∣ f ∧
      ∀ x, x c = 1 → x f ≠ 0 → x ∈ A.pts ∧ d₁ x ≠ 0 ∧ d₂ x ≠ 0 := by
    obtain ⟨N, g, ⟨e, a, p⟩, q⟩ := mul_mem r₁ r₂
    obtain ⟨j, t, m, v⟩ := (Z.homogenise hc a).exists
    replace v (x : Z.X.A →ₐ[k] k) (o : x c = 1) : x t = (x s.val ^ N * (d₁ x * d₂ x)) ^ F.p ^ e :=
      (v x o).trans ((p x trivial).trans (congrArg (· ^ F.p ^ e) (q x trivial o)))
    have nf : ev m₀ (h.val * s.val * t) ≠ 0 := by
      simp [v (ev m₀) one, n₁, n₂, (mem_slice.1 p₀).2, show ev m₀ h.val ≠ 0 from mt (Z.mem_pt _ h.mem).2 ne]
    obtain ⟨D, e⟩ := Z.exists_deg (h * s * ⟨_, t, m⟩) (ne_zero_of_map nf)
    exact ⟨D, _, e ▸ Variety.Form.mem _, nf, (dvd_mul_right ..).mul_right _, (dvd_mul_left ..).mul_right _, fun x o => by
      simp +contextual [v x o, A, mem_slice, o]⟩
  obtain ⟨R, _, _, _, _, i, ic, unit, onto, inj, dig, root⟩ := exists_model (c := c) (f := f) (p := F.p) ((f₁.union f₂).image Subtype.val)
    (Set.image_subset_iff.2 fun φ _ => slice_le ds φ.2)
  choose! w dig using fun φ (m : φ ∈ t₁ ∪ t₂) => dig _ ⟨φ, m, rfl⟩
  have xc (x : R →ₐ[k] k) : x.comp i c = 1 := by simp [ic]
  have pts (x : R →ₐ[k] k) := good _ (xc x) (unit.map x).ne_zero
  have mem : c * f ∈ Z.X.deg ((D + 1) • Z.H) := Z.X.mul_mem hc hf (succ_nsmul' ..).symm
  have key {x : R →ₐ[k] k} {m} (e : m.pair = (M (x.comp i)).pair) {j : ℕ} {s} (d : s ∈ Z.X.deg (j • Z.H)) : Z.val s m = Z.val c m ^ j * x (i s) := by
    rw [Z.val_eq_normal hc e ((val _ (pts x).1 c).trans (xc x)) d, val _ (pts x).1]; rfl
  have hit {m} (o : Z.val c m = 1) (z : Z.val f m ≠ 0) : ∃ x : R →ₐ[k] k, ∃ γ ∈ Γ, γ • (M (x.comp i)).pair = m.pair :=
    (onto (ev m) (mem_slice.2 ⟨o, z⟩)).imp fun x e => Z.unif.pt_eq.1 (Z.pt_eq_of_val fun f => (val _ (pts x).1 f).trans (AlgHom.congr_fun e f))
  refine ⟨{
    deg := D + 1, pos := D.succ_pos, f := c * f, mem, R, N, centre := m₀.pair
    pair := fun x => (M (x.comp i)).pair
    lower := fun i j l => w (w₁ i j l)
    upper := fun i j l => w (w₂ i j l)
    lower_eq := fun x => by simpa only [dig _ (.inl (w₁ _ _ _).2)] using e₁ _ (pts x).1 (pts x).2.1
    upper_eq := fun x => by simpa only [dig _ (.inr (w₂ _ _ _).2)] using e₂ _ (pts x).1 (pts x).2.2
    between := fun x _ _ _ => (near _ (pts x).1).between
    injective := fun x y e => inj x y (AlgHom.ext_of_adjoin_eq_top Z.adjoin_eq fun s d => ?_)
    range := fun m => ⟨fun z => ?_, fun ⟨x, γ, g, e⟩ => ?_⟩
    exists_fun := fun {j s} d => ⟨i s * unit.unit⁻¹.1 ^ j, fun x m e => ?_⟩
    exists_form := fun r => ?_ }, dh.mul_left _, rfl, (hit one nf).imp fun x ⟨γ, g, e⟩ => ?_⟩
  · obtain ⟨γ, g, e⟩ := Z.unif.pt_eq.1 e
    simpa [Z.val_smul _ γ g, val _ (pts x).1, ic] using key (m := γ • M (x.comp i)) e (j := 1) (s := s) (by simpa)
  · rw [map_mul, Pi.mul_apply, mul_ne_zero_iff] at z
    obtain ⟨m', e, o⟩ := Z.exists_normal hc z.1
    exact e ▸ hit o (mt ((Z.isForm hf).1.eq_zero trivial e).1 z.2)
  · rw [Ne, ← IsModular.eq_zero ⟨Z.isForm mem, Z.val_smul _⟩ g e, val _ (pts x).1]
    simp [ic, (unit.map x).ne_zero]
  · have := (unit.map x).ne_zero
    rw [key e d, key e mem, map_mul i, ic, one_mul, map_mul, map_pow, map_units_inv, unit.unit_spec, mul_assoc, ← mul_pow, mul_comm (x _)⁻¹, mul_inv_cancel_right₀ this]; ring
  · obtain ⟨e, N, a, p⟩ := root r
    obtain ⟨J, s, d, v⟩ := ((tendsto_add_atTop_nat (N * (D + 1))).eventually (Z.homogenise hc a)).exists
    replace d : s * f ^ J ∈ Z.X.deg (((N + J) * (D + 1)) • Z.H) := Z.X.mul_mem d (Z.X.pow_mem hf J) (by module)
    refine ⟨e, _, _, d, fun x m e => ?_⟩
    rw [key e d, key e mem, map_mul, map_mul, show x (i s) = x (i a) from v _ (xc x), p]; simp only [map_mul, map_pow, ic, map_one]; ring
  · rwa [(near _ (pts x).1).eq_one g (e ▸ .refl _), one_smul] at e

end ArthurParameters.Ambient.Locus
