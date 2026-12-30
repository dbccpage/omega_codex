import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Lattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Unfolding
noncomputable section
open Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {y : n → k} {φ : (n → k) → ℂ} {Γ : Type} [CommGroup Γ]
local notation "𝐞" => Z.K.emb X.Φ

theorem chr_add (a b : n → k) : chr y (a + b) = chr y a * chr y b := by simp [chr, mul_add, Complex.exp_add]
theorem chr_ne (a : n → k) : chr y a ≠ 0 := Complex.exp_ne_zero _

theorem exists_int {I : Type} [Fintype I] (x : I → k) : ∃ D : ℕ, D ≠ 0 ∧ ∀ i, IsIntegral ℤ (D * x i) := by
  classical
  obtain ⟨D, D0, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image x)
  obtain ⟨D, rfl | rfl⟩ := D.eq_nat_or_neg <;> exact ⟨D, by omega, by simpa using h⟩

theorem ball_per (h : φ ∈ ball X N y) : ∀ᶠ a in tower X n N, ∀ x, φ (x + a) = chr y a * φ x := by
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b; simp [a, b, mul_add]
  | neg _ _ a => simpa
  | mem _ h =>
    obtain ⟨a, x, y', c, e, l, -, rfl⟩ := h
    have (i : n) : ∀ᶠ t in tower X n N, IsIntegral ℤ (t i / a) := by
      simpa [div_eq_inv_mul] using CechFormalProperties.eventually_int (X := X) (N := N) (y := Pi.single i a⁻¹) fun b => by
        by_cases h : b.1 = i <;> simp [Z.K.emb, h]
        exact inv_mul_le_one_of_le₀ (l _ b.2.2) (norm_nonneg _)
    filter_upwards [CechFormalProperties.chr_congr e, eventually_all.2 this] with t e h z
    have (i : n) : IsIntegral ℤ ((z i + t i - x i) / a) ↔ IsIntegral ℤ ((z i - x i) / a) := by
      rw [add_sub_right_comm, add_div]; exact add_mem_cancel_right (H := integralClosure ℤ k) (h i)
    by_cases m : ∀ i, IsIntegral ℤ ((z i - x i) / a) <;> simp [this, m, chr_add, e]
    ring

theorem ball_bd (h : φ ∈ ball X N y) : ∃ D : ℕ, D ≠ 0 ∧ ∀ x, ‖φ x‖ ≤ D ∧ (φ x ≠ 0 → ∀ i, IsIntegral ℤ (D * x i)) := by
  have up {D E : ℕ} {x : k} (h : IsIntegral ℤ (D * x)) : IsIntegral ℤ ((E * D : ℕ) * x) := by simpa [mul_assoc] using h.nsmul E
  suffices ∃ (C : ℝ) (D : ℕ), D ≠ 0 ∧ ∀ x, ‖φ x‖ ≤ C ∧ (φ x ≠ 0 → ∀ i, IsIntegral ℤ (D * x i)) by
    obtain ⟨C, D, D0, h⟩ := this; obtain ⟨E, l⟩ := exists_nat_ge C
    exact ⟨(E + 1) * D, by positivity, fun x => ⟨(h x).1.trans (l.trans (Nat.cast_le.2 (by nlinarith [D0.pos]))),
      fun n i => up ((h x).2 n i)⟩⟩
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0, 1, by simp⟩
  | neg _ _ a => simpa using a
  | add f g _ _ a b =>
    obtain ⟨C, D, D0, a⟩ := a; obtain ⟨C', E, E0, b⟩ := b
    refine ⟨C + C', E * D, by positivity, fun x => ⟨norm_add_le_of_le (a x).1 (b x).1, fun n i => ?_⟩⟩
    by_cases z : f x = 0
    exacts [mul_comm D E ▸ up ((b x).2 (by simpa [z] using n) i), up ((a x).2 z i)]
  | mem _ h =>
    obtain ⟨a, x, y', c, -, l, -, rfl⟩ := h
    obtain ⟨D, D0, h⟩ := exists_int fun i : Option n => i.elim a x
    have a0 : a ≠ 0 := by
      rintro rfl
      have (σ : k →+* ℂ) : σ ∉ X.Φ := fun h => (l σ h).not_gt (by have := hp.out.pos; simp only [map_zero, norm_zero]; positivity)
      exact this _ ((X.type (Classical.arbitrary _)).2 (this _))
    refine ⟨‖c‖, D, D0, fun z => ⟨(norm_indicator_le_norm_self _ _).trans (by simp [chr, Complex.norm_exp]), fun n i => ?_⟩⟩
    convert ((h none).mul (Set.mem_of_indicator_ne_zero n i)).add (h i) using 1 <;> try rfl
    simp only [Option.elim]; field_simp; ring

theorem exists_lat {P : (n → k) → Prop} (h : ∀ᶠ x in tower X n N, P x) :
    ∃ L, X.IsLevel L ∧ (∀ᶠ x in tower X n N, 𝐞 x ∈ L) ∧ ∀ x, 𝐞 x ∈ L → P x := by
  obtain ⟨a, ha, h⟩ := tower_basis.eventually_iff.1 h
  exact ⟨_, CechLocalCohomology.isLevel_lat (CechFormalProperties.ne_of_norm ha), tower_basis.eventually_iff.2 ⟨a, ha, fun _ => CechLocalCohomology.mem_lat.2⟩, fun _ m => h (CechLocalCohomology.mem_lat.1 m)⟩

variable {L : Submodule ℤ (n × X.Φ → ℂ)}

theorem exists_emb (hL : X.IsLevel L) {z} (h : z ∈ L) : ∃ x, 𝐞 x = z := hL.tors.le (mem_tors h)

theorem exists_stable (γ : Γ →* GL n k) (aut : ∀ g, IsAut X (γ g))
    (bd : ∃ D : ℕ, D ≠ 0 ∧ ∀ g i j, IsIntegral ℤ (D * (γ g).val i j)) {P : (n → k) → Prop}
    (h : ∀ᶠ x in tower X n N, P x) : ∃ L, X.IsLevel L ∧ (∀ᶠ x in tower X n N, 𝐞 x ∈ L) ∧ (∀ x, 𝐞 x ∈ L → P x) ∧
      ∀ g, ∀ z ∈ L, (X.gl (γ g)).val *ᵥ z ∈ L := by
  obtain ⟨A, hA, ev, h⟩ := exists_lat h
  obtain ⟨D, D0, bd⟩ := bd
  obtain ⟨L, m⟩ : ∃ L : Submodule ℤ (n × X.Φ → ℂ), ∀ z, z ∈ L ↔ ∀ g, (X.gl (γ g)).val *ᵥ z ∈ A :=
    ⟨⨅ g, A.comap ((X.gl (γ g)).val.mulVecLin.restrictScalars ℤ), fun _ => Submodule.mem_iInf _⟩
  have le : L ≤ A := fun z h => by simpa using (m z).1 h 1
  have ev : ∀ᶠ x in tower X n N, 𝐞 x ∈ L := by
    let F : (n → n → 𝓞 k) →+ Matrix n n k := .mk' (fun B => .of fun i j => B i j / D) fun _ _ => by ext; simp [add_div]
    obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range fun g => (γ g).val)).1
      ((Submodule.fg_range F.toIntLinearMap).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g =>
        ⟨fun i j => ⟨_, bd g i j⟩, Matrix.ext fun i j => mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 D0)⟩)))
    have : ∀ B ∈ s, ∀ᶠ x in tower X n N, 𝐞 (B *ᵥ x) ∈ A := fun B hB => by
      obtain ⟨g, rfl⟩ := hs hB; exact (CechFormalProperties.tendsto_aut (aut g)).eventually ev
    filter_upwards [s.eventually_all.2 this] with x hx
    simp only [m, CechFormalProperties.gl_emb]
    exact fun g => (Submodule.span_le (p := A.comap ((𝐞).comp (mulVec.addMonoidHomLeft x)).toIntLinearMap)).2 hx
      (e.le (Submodule.subset_span ⟨g, rfl⟩))
  obtain ⟨B, hB, -, l⟩ := exists_lat ev
  have t : tors L = X.M n := ((tors_mono le).trans hA.tors.le).antisymm (hB.tors.ge.trans (tors_mono fun z hz => by
    obtain ⟨x, rfl⟩ := exists_emb hB hz; exact l x hz))
  refine ⟨L, ⟨inf_eq_right.2 le ▸ hA.lat.inf (hA.tors.trans t.symm), t, fun a x => ?_⟩, ev, fun x m => h x (le m),
    fun g z h => (m _).2 fun g' => by simpa using (m z).1 h (g' * g)⟩
  simp only [m, CechFormalProperties.gl_emb, mulVec_smul]; exact fun h g => hA.smul _ _ (h g)

theorem ball_reps (h : φ ∈ ball X N y) (hL : X.IsLevel L) :
    ∃ s : Finset (n → k), (∀ x ∈ s, φ x ≠ 0) ∧ ∀ z, φ z ≠ 0 → ∃ x ∈ s, 𝐞 (z - x) ∈ L := by
  classical
  obtain ⟨D, D0, h⟩ := ball_bd h
  obtain ⟨s, hs⟩ := CechLocalCohomology.exists_reps hL (CechLocalCohomology.isLevel_lat (a := (D : k)⁻¹) (by simpa))
  choose! f a b using fun x (h : ∃ z, φ z ≠ 0 ∧ 𝐞 (z - x) ∈ L) => h
  refine ⟨{x ∈ s.image f | φ x ≠ 0}, fun _ h => (Finset.mem_filter.1 h).2, fun z hz => ?_⟩
  obtain ⟨x, hx, e⟩ := hs z (CechLocalCohomology.mem_lat.2 (by simpa [mul_comm] using (h z).2 hz))
  exact ⟨f x, Finset.mem_filter.2 ⟨s.mem_image_of_mem f hx, a x ⟨z, hz, e⟩⟩, by simpa using sub_mem e (b x ⟨z, hz, e⟩)⟩

theorem vanish_conn (h : Vanishes X φ) (hL : X.IsLevel L) (per : ∀ a, 𝐞 a ∈ L → ∀ x, φ (x + a) = chr y a * φ x) {x}
    (hx : X.IsConn L x) : φ x = 0 := by
  obtain ⟨M, hM⟩ := (eventually_all.2 fun b : n × X.Φ => (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 hp.out.one_lt)).eventually_ge_atTop ‖X.ι (b.2.1 (x b.1))‖).exists
  obtain ⟨a, ha, z⟩ := tower_basis.eventually_iff.1 (h M)
  choose s s1 s2 s3 using fun i => CechFormalProperties.exists_unit_den (X := X) (x := x i / a) fun σ hσ => by
    simpa [ha σ hσ] using div_le_one_of_le₀ (hM (i, ⟨σ, hσ⟩)) (by positivity)
  let I {L} (hL : X.IsLevel (n := n) L) : Ideal (𝓞 k) := ⟨⟨⟨{c | 𝐞 ((c : k) • x) ∈ L}, fun a b => by simpa [add_smul] using L.add_mem a b⟩,
    by simp⟩, fun c _ h => by simpa [mul_smul] using hL.smul c _ h⟩
  have : 1 ∈ I (CechLocalCohomology.isLevel_lat (CechFormalProperties.ne_of_norm ha)) ⊔ I hL := CechLocalCohomology.ideal_eq_top fun w => by
    by_cases hw : w ∈ X.conn; swap
    · exact (hx w hw).imp fun c h => ⟨h.1, Ideal.mem_sup_right h.2⟩
    obtain ⟨σ, hσ, e⟩ := hw
    refine ⟨⟨∏ i, s i, IsIntegral.prod _ fun i _ => s1 i⟩, fun m => ((e _).1 m).ne (show ‖X.ι (σ (∏ i, s i))‖ = 1 by simp [s3 _ σ hσ]),
      Ideal.mem_sup_left (CechLocalCohomology.mem_lat.2 fun i => ?_)⟩
    change IsIntegral ℤ ((∏ i, s i) * x i / a)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_div_assoc, mul_assoc]
    exact (IsIntegral.prod _ fun i _ => s1 i).mul (s2 i)
  obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 this
  have := per _ hc ((b : k) • x)
  rwa [z (CechLocalCohomology.mem_lat.1 hb), mul_zero, ← add_smul, show (b : k) + c = 1 from congrArg Subtype.val e, one_smul] at this

variable (X N φ) in
def off : Set (ChartCandidate (n × X.Φ)) := {U | IsChart X N U ∧ ∀ x, φ x ≠ 0 → U.2 (𝐞 x) = 0}

theorem off_far (h : φ ∈ ball X N y) : off X N φ ∈ chartsAvoidingLatticeFilter X n N :=
  CechFormalProperties.chartsAvoidingLatticeFilter_basis.mem_iff.2 ((ball_bd h).imp fun _ h => ⟨h.1, fun _ m => ⟨m.1, fun x n => m.2 x ((h.2 x).2 n)⟩⟩)

theorem exists_cover (h : φ ∈ ball X N y) (van : Vanishes X φ) : ∃ L, X.IsLevel L ∧ (∀ᶠ x in tower X n N, 𝐞 x ∈ L) ∧
    ∀ z, (∀ x, 𝐞 x = z → φ x = 0) → ∃ U ∈ off X N φ, IsAff L {z | U.2 z ≠ 0} ∧ ‖X.ι (U.2 0)‖ = 1 ∧ U.2 z ≠ 0 := by
  obtain ⟨L, hL, ev, per⟩ := exists_lat (ball_per h)
  obtain ⟨s, ne, hs⟩ := ball_reps h hL
  refine ⟨L, hL, ev, fun z hz => ?_⟩
  obtain ⟨c, c0, cz, cs⟩ := X.exists_chart hL {0} s {z} (fun a ha b hb c => ne b hb (vanish_conn van hL per (by
    simpa [CMTypeData.IsConn, Finset.mem_singleton.1 ha] using c))) (fun _ m b hb c => ne b hb (by
      rw [Finset.mem_singleton.1 m] at c
      obtain ⟨a, e⟩ := exists_emb hL c
      simpa [per a (e ▸ c), chr_ne] using hz (b + a) (by simp [e])))
  have c0 := (c0 0 (by simp)).2
  refine ⟨(c.H, c.θ), ⟨⟨⟨c.int.mem.1, ev.mono fun a ha => by rw [CechFormalProperties.chr_zero, one_smul]; exact c.int.mem.2 _ ha, hL.tors ▸ c.int.le⟩,
    c.pol.pos, ⟨_, ev, fun a ha b hb => c.pol.even _ ha _ hb⟩, _, ⟨0, rfl⟩, c0⟩, fun x hx => by_contra fun m => ?_⟩, c.isAff,
    by simpa [normalisedValue] using c0, cz z (by simp)⟩
  obtain ⟨b, hb, e⟩ := hs x hx
  exact cs b hb ((c.isAff.add_mem_iff e).1 (by rwa [map_sub, add_sub_cancel]))

theorem dvd_iff : Dvd X N y ↔ ∀ a, ‖X.ι (𝐞 y a)‖ ≤ 1 / p ^ N := forall_congr' fun _ =>
  (le_div_iff₀ (by have := hp.out.pos; positivity)).symm

theorem dvd_vecMul (h : Dvd X N y) {B : Matrix n n k} (hB : ∀ i, Dvd X 0 (B i)) : Dvd X N (y ᵥ* B) := dvd_iff.2 fun a => by
  change ‖X.ι (a.2.1 (∑ i, y i * B i a.1))‖ ≤ _
  simp only [map_sum, map_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
    (norm_mul_le_of_le (dvd_iff.1 h (i, a.2)) (dvd_iff.1 (hB i) a)).trans (by simp)

theorem dvd_add {y'} (h : Dvd X N y) (h' : Dvd X N y') : Dvd X N (y + y') := dvd_iff.2 fun a => by
  simp only [map_add, Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (dvd_iff.1 h a) (dvd_iff.1 h' a))

variable (X N y φ) in
def sym : Subgroup (GL n k) where
  carrier := {g | IsAut X g ∧ Dvd X N (y ᵥ* g.val - y) ∧ ∀ x, φ (g.val *ᵥ x) = φ x}
  one_mem' := ⟨fun i => and_self_iff.2 fun a => by by_cases h : i = a.1 <;> simp [Z.K.emb, h], by simp [Dvd]⟩
  mul_mem' {g h} a b := ⟨fun i => ⟨dvd_vecMul (a.1 i).1 fun j => (b.1 j).1, dvd_vecMul (b.1 i).2 fun j => (a.1 j).2⟩,
    by simpa [sub_vecMul] using dvd_add (dvd_vecMul a.2.1 fun j => (b.1 j).1) b.2.1,
    fun x => by rw [Units.val_mul, ← mulVec_mulVec, a.2.2, b.2.2]⟩
  inv_mem' {g} a := ⟨CechFormalProperties.aut_inv a.1, fun b => by
    have := dvd_vecMul a.2.1 (fun j => (a.1 j).2) b
    rwa [sub_vecMul, vecMul_vecMul, Units.mul_inv, vecMul_one, ← neg_sub, map_neg, Pi.neg_apply, map_neg, norm_neg] at this,
    fun x => by rw [← a.2.2, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

theorem off_pull {g} (h : g ∈ sym X N y φ) {U} (m : U ∈ off X N φ) : ChartCandidate.pull (X.gl g) U ∈ off X N φ :=
  ⟨CechFormalProperties.chart_pull (CechFormalProperties.tendsto_aut h.1) m.1, fun x n => (congrArg U.2 (CechFormalProperties.gl_emb x)).trans (m.2 _ (by rwa [h.2.2]))⟩

abbrev Tor (r : ℕ) : Type := Multiplicative (Fin r → ℤ)

def gen (i : Fin r) : Tor r := .ofAdd (Pi.single i 1)

theorem tor_mem (P : Subgroup (Tor r)) (h : ∀ i, gen i ∈ P) (m) : m ∈ P := by
  rw [← ofAdd_toAdd m, pi_eq_sum_univ' m.toAdd, ofAdd_sum]
  exact prod_mem fun i _ => by rw [ofAdd_zsmul]; exact zpow_mem (h i) _

theorem tor_ind {P : Tor r → Prop} (gen : ∀ i, P (gen i)) (one : P 1) (mul : ∀ a b, P a → P b → P (a * b)) (inv : ∀ a, P a → P a⁻¹) (m) : P m :=
  tor_mem ⟨⟨⟨{m | P m}, mul _ _⟩, one⟩, inv _⟩ gen m

variable {v : Module.Basis (Fin d) ℂ (n × X.Φ → ℂ)} {u : Fin r → GL n k}

theorem exists_hom (hu : IsTorus X v u) (hd : ∀ i, IsDiag v (X.gl (u i))) : ∃ γ : Tor r →* GL n k, (∀ i, γ (gen i) = u i) ∧
    (∀ m σ, (X.gl (γ m)).val *ᵥ v σ = (∏ i, eig v (X.gl (u i)) σ ^ m.toAdd i) • v σ) ∧
    ∀ m (H : Matrix _ _ ℂ), H.PosDef → pullbackHermitianForm (X.gl (γ m)).val H = H → m = 1 := by
  have co (i j) : Commute (u i) (u j) := by
    have : X.gl (u i * u j) = X.gl (u j * u i) := Units.ext (toLin'.injective (v.ext fun σ => by
      simp only [toLin'_apply, map_mul, Units.val_mul, ← mulVec_mulVec, hd _ σ, mulVec_smul]; exact smul_comm _ _ _))
    exact Units.ext (ext_iff_mulVec.2 fun x => X.emb_injective (by rw [← CechFormalProperties.gl_emb, this, CechFormalProperties.gl_emb]))
  obtain ⟨γ, hγ⟩ : ∃ γ : Tor r →* GL n k, ∀ i, γ (gen i) = u i :=
    ⟨(MonoidHom.noncommPiCoprod (fun i => zpowersHom _ (u i)) fun i j _ _ _ => (co i j).zpow_zpow _ _).comp
      (MulEquiv.funMultiplicative _ _).toMonoidHom, fun i =>
      (MonoidHom.noncommPiCoprod_mulSingle (fun i => zpowersHom _ (u i)) (hcomm := fun i j _ _ _ => (co i j).zpow_zpow _ _) i
        (.ofAdd 1)).trans (zpow_one _)⟩
  have ne (i σ) : eig v (X.gl (u i)) σ ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 ((hu.norm i).trans_ne one_ne_zero)) σ (Finset.mem_univ _)
  have e (m σ) : (X.gl (γ m)).val *ᵥ v σ = (∏ i, eig v (X.gl (u i)) σ ^ m.toAdd i) • v σ := by
    induction m using tor_ind with
    | gen i => rw [hγ, hd]; simp [gen, Pi.single_apply]
    | one => simp
    | mul a b x y =>
      rw [map_mul, map_mul, Units.val_mul, ← mulVec_mulVec, y, mulVec_smul, x, smul_smul, mul_comm]
      simp [zpow_add₀ (ne _ _), Finset.prod_mul_distrib]
    | inv a x =>
      simp only [toAdd_inv, Pi.neg_apply, _root_.zpow_neg, Finset.prod_inv_distrib, map_inv]
      rw [eq_inv_smul_iff₀ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ne _ _)), ← mulVec_smul, ← x, mulVec_mulVec,
        Units.inv_mul, one_mulVec]
  refine ⟨γ, hγ, e, fun m H pos q => funext fun i => Int.cast_eq_zero.1
    (Fintype.linearIndependent_iff.1 hu.indep (fun i => m.toAdd i) (funext fun σ => ?_) i)⟩
  have a := herm_pullbackHermitianForm (H := H) (X.gl (γ m)).val (v σ) (v σ)
  have b : herm H (v σ) (v σ) ≠ 0 := by simpa [herm] using (pos.dotProduct_mulVec_pos (star_ne_zero.2 (v.ne_zero σ))).ne'
  rw [q, e, herm_smul_left, herm_smul_right, ← mul_assoc, eq_comm, mul_eq_right₀ b] at a
  have a := congrArg (Real.log ‖·‖) a
  simp only [norm_mul, norm_star, ← sq, Real.log_pow, norm_prod] at a
  rw [Real.log_prod fun i _ => norm_ne_zero_iff.2 (zpow_ne_zero _ (ne _ _))] at a
  simpa using a

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
