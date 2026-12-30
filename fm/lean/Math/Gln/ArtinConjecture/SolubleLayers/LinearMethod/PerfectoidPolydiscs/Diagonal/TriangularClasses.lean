import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.TorusAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Points.PolydiscValues
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc Wall
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

theorem apply_lA_eq_zero {x : Pt p (Hol (EntryDisc F))} (hx : x ∈ spec _) (h : ∀ i, x (Hol.coord _ i 1) = 0) (τ) : x (lA F τ) = 0 := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  let ψ := (Algebra.ofId ℂ_[p] Ω).comp (Hol.ev (EntryDisc F) 0)
  have e : Pt.of ψ = cpt _ 0 := by ext; simp [ψ, cpt]
  have z (φ : Hol (EntryDisc F) →ₐ[ℂ_[p]] Ω) (i) (h : Pt.of φ (Hol.coord _ i 1) = 0) (a) (ha : a ≠ 0) : φ (Hol.coord _ i a) = 0 :=
    norm_eq_zero.1 ((BerkovichPoints.norm_char (BerkovichPoints.coords φ i) a).trans (by rw [BerkovichPoints.coords_apply, ← Pt.of_apply, h, Real.zero_rpow (by simpa using ha)]))
  rw [BerkovichPoints.hom_ext hx (e ▸ cpt_mem _ 0) fun i a => ?_]
  · simp [ψ, Model.l]
  · rcases eq_or_ne a 0 with rfl | ha
    · exact (BerkovichPoints.coords φ i).map_zero_eq_one.trans (BerkovichPoints.coords ψ i).map_zero_eq_one.symm
    · rw [z φ i (h i) a ha, z ψ i (by rw [e, cpt, Pt.of_apply, BerkovichPoints.ev_coord]; exact (𝔈.rad_eq_T 0).symm.trans 𝔈.rad_origin) a ha]

abbrev diagonalEntry₂ (k : Fin N) (x : Pt p (Hol (MatrixDisc F N))) : Pt p (Hol (EntryDisc F)) := x.comap (entry F k k)

theorem mem_invertibleLocus {x} (hx : x ∈ spec _) (t : x ∈ Tri F N) (h : ∀ k τ, diagonalEntry₂ k x (lA F τ) ≠ 0) : x ∈ InvertibleLocus F N := ⟨hx, fun τ => by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  rw [Pt.of_apply, AlgHom.map_det, Matrix.det_of_upperTriangular, norm_prod]
  · exact Finset.prod_ne_zero_iff.2 fun k _ => h k τ
  · intro i j lt
    exact norm_eq_zero.1 (apply_lA_eq_zero (mapsTo_entry i j hx) (fun b => by rw [Pt.comap_apply, entry_coord]; exact t (b, i, j) lt) τ)⟩

variable (F) in
def orb (P : Fin F.a → 𝔈.X) (v : K) : Pt p (Hol (EntryDisc F)) := cpt _ (𝔈.lin (F.mulM v) P)

structure Bump (P : Fin F.a → 𝔈.X) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (g : Pt p (Hol (EntryDisc F)) → ℂ_[p]) (s : Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ) : Prop where
  bdd : ∃ ρ < 1, ∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ i, orb F P v (Hol.coord _ i 1) < ρ
  finite : (Set.range g).Finite
  cont : ∀ i, Continuous (s i)
  near : ∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ᶠ x in 𝓝 (orb F P v), g x = (χ v : ℂ_[p])⁻¹
  reg : ∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ᶠ x in 𝓝 (orb F P v), x ∈ spec _ → (∀ i, 0 < s i x) → ∀ τ, x (lA F τ) ≠ 0
  shrink : ∀ {Q : Pt p (Hol (EntryDisc F)) → Prop}, (∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ᶠ x in 𝓝 (orb F P v), Q x) →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ spec _, x ∈ tsupport g → (∀ i, s i x ≤ r) → Q x

namespace Bump
variable {P : Fin F.a → 𝔈.X} {χ : Kˣ →ₜ* ℂ_[p]ˣ} {g g' : Pt p (Hol (EntryDisc F)) → ℂ_[p]} {s : Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ} (h : Bump P χ g s)
include h
theorem const : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ spec _, (∀ i, s i x ≤ r) → ∃ c, ∀ᶠ y in 𝓝 x, g y = c := by
  filter_upwards [h.shrink (Q := fun x => ∃ c, ∀ᶠ y in 𝓝 x, g y = c) fun v hv => (h.near v hv).eventually_nhds.mono fun _ h => ⟨_, h⟩] with r hr x hx le
  by_cases m : x ∈ tsupport g
  exacts [hr x hx m le, ⟨0, notMem_tsupport_iff_eventuallyEq.1 m⟩]

theorem unique (h' : Bump P χ g' s) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ spec _, (∀ i, s i x ≤ r) → g =ᶠ[𝓝 x] g' := by
  have (v : Kˣ) (hv : ‖(v : K)‖ = 1) : ∀ᶠ x in 𝓝 (orb F P v), g =ᶠ[𝓝 x] g' :=
    (((h.near v hv).and (h'.near v hv)).mono fun _ h => h.1.trans h.2.symm).eventually_nhds
  filter_upwards [h.shrink this, h'.shrink this] with r a b x hx le
  by_contra n
  exact n ((notMem_tsupport_iff_eventuallyEq.1 fun m => n (a x hx m le)).trans (notMem_tsupport_iff_eventuallyEq.1 fun m => n (b x hx m le)).symm)

theorem perm (w : Equiv.Perm (Fin F.a)) : Bump P χ g (s ∘ w) :=
  ⟨h.bdd, h.finite, fun _ => h.cont _, h.near, fun v hv => (h.reg v hv).mono fun _ a b c => a b (w.surjective.forall.2 c),
    fun k => (h.shrink k).mono fun _ a x b c d => a x b c (w.surjective.forall.2 d)⟩

theorem scale {c : Fin F.a → ℝ} (hc : ∀ i, 0 < c i) : Bump P χ g fun i x => c i * s i x :=
  ⟨h.bdd, h.finite, fun i => continuous_const.mul (h.cont i), h.near,
    fun v hv => (h.reg v hv).mono fun _ a b d => a b fun i => pos_of_mul_pos_right (d i) (hc i).le, fun k => by
      obtain ⟨b, hb, pos⟩ := ((h.shrink k).and self_mem_nhdsWithin).exists
      filter_upwards [eventually_all.2 fun i => Ioc_mem_nhdsGT (mul_pos (hc i) pos)] with r hr x a m le
      exact hb x a m fun i => le_of_mul_le_mul_left ((le i).trans (hr i).2) (hc i)⟩
end Bump

variable {P : Fin N → Fin F.a → 𝔈.X} {χ : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} (g : Fin N → Pt p (Hol (EntryDisc F)) → ℂ_[p]) (s : Fin N → Fin F.a → Pt p (Hol (EntryDisc F)) → ℝ)

def amp : AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N)) := AlexanderSpanierDeRhamCochain.step (fun x => ∏ k, g k (diagonalEntry₂ k x)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N
def diagonalRadius (j : LegIndex F N) (x : Pt p (Hol (MatrixDisc F N))) : ℝ := s j.1 j.2 (diagonalEntry₂ j.1 x)
def box (a b : ℝ) : Set (Pt p (Hol (MatrixDisc F N))) := {x ∈ InvertibleLocus F N ∩ Tri F N | ∀ j, diagonalRadius s j x ∈ Set.Icc a b}
def HasCls (B : CompactSupportDeRham (InvertibleLocus F N ∩ Tri F N) (dimY F N)) : Prop :=
  ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ r : LegIndex F N → ℝ, (∀ j, r j ∈ Set.Ioc 0 b) → CompactSupportDeRham.RepresentsClass₃ (walls (diagonalRadius s) r * amp g) B

theorem dim_add : (Fintype.card (LegIndex F N) : ℤ) + dimSubLegCount F N = dimY F N := add_sub_cancel _ _
variable {g s} {B B' : CompactSupportDeRham (InvertibleLocus F N ∩ Tri F N) (dimY F N)}
theorem dia_mem_tsupport_of_germ_ne_zero {x} (h : germ x (amp g) ≠ 0) (k) : diagonalEntry₂ k x ∈ tsupport (g k) := by
  contrapose! h
  rw [amp, map_mul, germ_const (c := 0), zero_smul, zero_mul]
  exact (((Pt.continuous_comap _).tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.1 h)).mono fun y hy => Finset.prod_eq_zero (Finset.mem_univ k) hy

theorem exists_low {r : LegIndex F N → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ j, r j ∈ Set.Ioc 0 b) : ∃ a ∈ Set.Ioo 0 b, ∀ j, r j ∈ Set.Icc a b :=
  ((eventually_all.2 fun j => Ioc_mem_nhdsGT (h j).1).and (Ioo_mem_nhdsGT hb)).exists.imp fun _ k => ⟨k.2, fun j => ⟨(k.1 j).2, (h j).2⟩⟩

theorem HasCls.scale (h : HasCls g s B) {c : Fin N → Fin F.a → ℝ} (hc : ∀ k i, 0 < c k i) : HasCls g (fun k i x => c k i * s k i x) B := by
  obtain ⟨b, hb, pos⟩ := (h.and self_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 fun j : LegIndex F N => Ioc_mem_nhdsGT (mul_pos (hc j.1 j.2) pos)] with b' hb' r hr
  have := hb (fun j => r j / c j.1 j.2) fun j => ⟨div_pos (hr j).1 (hc _ _), (div_le_iff₀' (hc _ _)).2 ((hr j).2.trans (hb' j).2)⟩
  simpa only [walls, diagonalRadius, le_div_iff₀' (hc _ _)] using this

variable (F N) in
theorem exists_order : ∃ w : Equiv.Perm (LegIndex F N), ∀ φ : LegIndex F N → AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N)),
    (AlexanderSpanierDeRhamCochain.prod fun k => AlexanderSpanierDeRhamCochain.prod fun i => φ (k, i)) = AlexanderSpanierDeRhamCochain.prod (φ ∘ w) := by
  let L : List (LegIndex F N) := Finset.univ.toList ×ˢ Finset.univ.toList
  let e := (Finset.nodup_toList (.univ : Finset (LegIndex F N))).getEquivOfForallMemList _ (by simp)
  let e' := ((Finset.nodup_toList _).product (Finset.nodup_toList _)).getEquivOfForallMemList L (by simp [L])
  have l := Fin.equiv_iff_eq.1 ⟨e.trans e'.symm⟩
  refine ⟨e.symm.trans ((finCongr l).trans e'), fun φ => ?_⟩
  have : Finset.univ.toList.map (e.symm.trans ((finCongr l).trans e')) = L := List.ext_getElem (by rw [List.length_map, l]) fun n a b => by
    rw [List.getElem_map]
    exact congrArg ((finCongr l).trans e') (e.symm_apply_apply ⟨n, l ▸ b⟩)
  unfold AlexanderSpanierDeRhamCochain.prod
  rw [← List.map_map, this]
  dsimp only [L]
  induction (Finset.univ : Finset (Fin N)).toList with
  | nil => rfl
  | cons k l ih => simp [ih, Function.comp_def]

theorem germ_prod {R ι : Type} [CommRing R] [Algebra ℂ_[p] R] [Fintype ι] {x : Pt p R} (g : ι → Pt p R → ℂ_[p]) (φ : ι → AlexanderSpanierDeRhamCochain p R)
    (h : ∀ i, germ x (φ i) ≠ 0 → ∃ c, ∀ᶠ y in 𝓝 x, g i y = c) :
    germ x (AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.step (g i) * φ i) = germ x (AlexanderSpanierDeRhamCochain.prod φ) * germ x (AlexanderSpanierDeRhamCochain.step fun y => ∏ i, g i y) := by
  rw [← Finset.prod_fn, ← Finset.prod_map_toList, AlexanderSpanierDeRhamCochain.prod, AlexanderSpanierDeRhamCochain.prod]
  induction (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    by_cases z : germ x (φ i) = 0
    · simp [z]
    · obtain ⟨c, hc⟩ := h i z
      simp [germ_const hc, mul_assoc]

variable (H : ∀ k, Bump (P k) (χ k) (g k) (s k))
include H
theorem continuous_diagonalRadius (j) : Continuous (diagonalRadius s j) := ((H j.1).cont j.2).comp (Pt.continuous_comap _)

theorem eventually_closed_amp : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ a > 0, deRhamComplex.Closed (box s a b) (dimSubLegCount F N) (amp g) := by
  obtain ⟨ρ, h, hρ⟩ : ∃ ρ, (∀ k, ∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ i, orb F (P k) v (Hol.coord _ i 1) < ρ) ∧ ρ ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    refine ((eventually_all.2 fun k => ?_).and (Ioo_mem_nhdsLT (by norm_num))).exists
    obtain ⟨ρ, hρ, h⟩ := (H k).bdd
    filter_upwards [Ioo_mem_nhdsLT hρ] with ρ' l v hv i using (h v hv i).trans l.1
  filter_upwards [eventually_all.2 fun k => (H k).const, eventually_all.2 fun k => (H k).shrink (H k).reg, eventually_all.2 fun k =>
    (H k).shrink fun v hv => eventually_all.2 fun i => ((Pt.continuous_val _).tendsto _).eventually_le_const (h k v hv i)] with b h1 h2 h3 a ha
  have hρ' : ρ ∈ Set.Ioo 0 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have c : deRhamComplex.Cocycle (box s a b) (0 + dimSubLegCount F N) (amp g) := by
    refine (step_cocycle (((Set.Finite.pi fun k => (H k).finite).image (∏ k, · k)).subset ?_) fun x hx => ?_).mul (cocycle_topClass _)
    · rintro _ ⟨x, rfl⟩; exact ⟨fun k => g k (diagonalEntry₂ k x), by simp, rfl⟩
    · choose c hc using fun k => h1 k _ (mapsTo_entry k k hx.1.1.1) fun i => (hx.2 (k, i)).2
      exact ⟨∏ k, c k, (eventually_all.2 fun k => ((Pt.continuous_comap _).tendsto x).eventually (hc k)).mono fun y hy => Finset.prod_congr rfl fun k _ => hy k⟩
  rw [zero_add] at c
  refine ⟨⟨c.deg, c.reg, ball _ ρ ∩ (Tri F N ∩ ({x | ∀ j, diagonalRadius s j x ∈ Set.Icc a b} ∩ {x | ∀ k, diagonalEntry₂ k x ∈ tsupport (g k)})), ?_,
    (isCompact_ball _ hρ.2).inter_right ?_, fun x ⟨⟨⟨y, t⟩, m⟩, n⟩ => ?_⟩, c.closed⟩
  · rintro x ⟨y, t, m, n⟩
    replace y := ((mem_ball_iff _ hρ').1 y).1
    exact ⟨⟨mem_invertibleLocus y t fun k => h2 k _ (mapsTo_entry k k y) (n k) (fun i => (m (k, i)).2) (mapsTo_entry k k y) fun i => ha.trans_le (m (k, i)).1, t⟩, m⟩
  · simp only [Tri, Set.setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun j => isClosed_Icc.preimage (continuous_diagonalRadius H j)).inter
      (isClosed_iInter fun k => (isClosed_tsupport _).preimage (Pt.continuous_comap _)))
  · by_contra z
    have u := dia_mem_tsupport_of_germ_ne_zero (mt germ_eq_zero.1 z)
    refine n ⟨BerkovichPoints.mem_ball hρ' y.1 (coord_le t (not_not.1 fun k => z (AlexanderSpanierDeRhamCochain.mul_null _ (topClass_mem_null k))) hρ.1.le fun k i => ?_), t, m, u⟩
    simpa using h3 k _ (mapsTo_entry k k y.1) (u k) (fun i => (m (k, i)).2) i

theorem exists_hasCls : ∃ B, HasCls g s B := by
  obtain ⟨b, hb, pos⟩ := ((eventually_closed_amp H).and self_mem_nhdsWithin).exists
  have c {a} (ha : 0 < a) {r : LegIndex F N → ℝ} (hr : ∀ j, r j ∈ Set.Icc a b) := CompactSupportDeRham.is (k := dimY F N) (dim_add (F := F) ▸
    walls_closed (r := r) (Set.sep_subset _ _) (hb a ha) (continuous_diagonalRadius H) fun x hx e => ⟨hx, fun j => (e j).symm ▸ hr j⟩)
  refine ⟨CompactSupportDeRham.cls _ _ (walls (diagonalRadius s) (fun _ => b) * amp g), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT pos] with b' hb' r hr
  obtain ⟨a, ha, hr⟩ := exists_low pos fun j => ⟨(hr j).1, (hr j).2.trans hb'.2⟩
  have k (_ : LegIndex F N) : b ∈ Set.Icc a b := ⟨ha.2.le, le_rfl⟩
  exact ⟨(c ha.1 hr).1, ((c ha.1 hr).eq_iff (c ha.1 k)).1 (dim_add (F := F) ▸
    walls_radii (Set.sep_subset _ _) (hb a ha.1) (continuous_diagonalRadius H) (fun x hx e => ⟨hx, e⟩) hr k)⟩

omit H in
theorem is_of_exact {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)} {k φ ψ} {B : CompactSupportDeRham Z k} (h : CompactSupportDeRham.RepresentsClass₃ ψ B) (e : deRhamComplex.Exact Z k (φ - ψ)) :
    CompactSupportDeRham.RepresentsClass₃ φ B := by
  simpa using CompactSupportDeRham.RepresentsClass₃.add ⟨isSoft_deRham.closed e, (CompactSupportDeRham.cls_eq_zero (isSoft_deRham.closed e)).2 e⟩ h

theorem hasCls_zero (k) {i j} (ne : i ≠ j) (le : ∀ v : Kˣ, ‖(v : K)‖ = 1 → ∀ᶠ x in 𝓝 (orb F (P k) v), x ∈ spec _ → s k i x ≤ s k j x) : HasCls g s 0 := by
  filter_upwards [eventually_closed_amp H, self_mem_nhdsWithin, (H k).shrink le] with b hb pos le r hr
  obtain ⟨a, ha, hr⟩ := exists_low pos hr
  refine is_of_exact .zero ?_
  rw [sub_zero, ← dim_add]
  exact walls_le (Set.sep_subset _ _) (hb a ha.1) (continuous_diagonalRadius H) (fun x hx e => ⟨hx, e⟩) ha.2 hr (i := (k, i)) (j := (k, j)) (by simpa)
    fun x hx n => le _ (mapsTo_entry k k hx.1.1.1) (dia_mem_tsupport_of_germ_ne_zero n k) (fun i => (hx.2 (k, i)).2) (mapsTo_entry k k hx.1.1.1)

theorem HasCls.change {g' : Fin N → _} (H' : ∀ k, Bump (P k) (χ k) (g' k) (s k)) (h : HasCls g s B) : HasCls g' s B := by
  obtain ⟨B', h'⟩ := exists_hasCls H'
  filter_upwards [h, h', eventually_all.2 fun k => (H' k).unique (H k)] with b h h' e r hr
  refine is_of_exact (h r hr) (exact_of_germ (h' r hr).1.deg (h r hr).1.deg fun x hx => ?_)
  simp only [amp, map_mul]
  by_cases! m : ∀ j, diagonalRadius s j x = r j
  · rw [germ_step ((eventually_all.2 fun k => ((Pt.continuous_comap _).tendsto x).eventually
      (e k _ (mapsTo_entry k k hx.1.1) fun i => (m (k, i)).trans_le (hr _).2)).mono fun y hy => Finset.prod_congr rfl fun k _ => hy k)]
  · rw [m.elim (walls_zero (continuous_diagonalRadius H)), zero_mul, zero_mul]

theorem HasCls.perm (h : HasCls g s B) (w : Equiv.Perm (LegIndex F N)) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), CompactSupportDeRham.RepresentsClass₃ (walls (diagonalRadius s ∘ w) (fun _ => b) * amp g) (((w.sign : ℤ) : ℂ_[p]) • B) := by
  filter_upwards [eventually_closed_amp H, self_mem_nhdsWithin, h] with b hb pos h
  refine is_of_exact ((h (fun _ => b) fun _ => ⟨pos, le_rfl⟩).smul _) ?_
  rw [← dim_add]
  exact walls_perm (Set.sep_subset _ _) (hb _ (half_pos pos)) (continuous_diagonalRadius H) (fun x hx e => ⟨hx, e⟩) (half_lt_self pos)
    (fun _ => ⟨(half_lt_self pos).le, le_rfl⟩) w
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
