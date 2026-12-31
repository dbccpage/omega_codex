import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.TemperedOfDecay
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.DirectIntegral
import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.CoverOrbits
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc intMap exp_blocks)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
open MeasureTheory
open scoped AdeleRing

theorem root_entry {α : C.Root} (p : α.Pos) (c : K) {i a b} (e : G.wt a = G.wt b + C.A i) : (root G α c).1.1 a b = (if α = C.simple i then c else 0) * G.e i a b := by
  have le : C.A i ⬝ᵥ C.reg ≤ α.wt ⬝ᵥ C.reg := Int.le_of_dvd p <| by
    rw [← KatoIdentity.coef_root α, ← dotProduct_mulVec]; exact Finset.dvd_sum fun j _ => by simp [mulVec, A_reg]
  have := (G.prod_sub_prod C.reg (l := [α]) (c := fun _ => c) (d := 0) (k := α.wt ⬝ᵥ C.reg) (by simpa using! p) (by simp)).2 a b (by simp [e]; omega)
  have ne : a ≠ b := by rintro rfl; simpa using congrFun e i
  rw [show (root G α c).1.1 a b = c * G.E α a b by simpa [ne, sub_eq_zero, root] using this]
  split_ifs with k
  · rw [k, G.E_simple]
  · simp [show G.E α a b = 0 from by_contra fun ne => k (Root.wt_injective (by simp [← G.wt_E α a b ne, e]))]

theorem isUnipotent_root {α : C.Root} (p : α.Pos) (c : K) : G.IsUnipotent (root G α c).1 := G.isUnipotent_iff.2 (G.x_mem_U α _ p c)

theorem exists_unipotent {x} (m : x ∈ IwahoriSubgroup₂ G v) : ∃ u : G.points K, G.IsUnipotent u.1 ∧ ∀ a b, u.1.1 a b = 0 → Valued.v (x.1.1 a b) < 1 := by
  obtain ⟨u, p, z, u', q, rfl⟩ := KatoIdentity.factor_points G (disc v) C.isRegular_reg m
  refine ⟨u, G.isUnipotent_iff.2 p.1, fun a b e => (KatoIdentity.mem_pow_iff (k := 1) |>.1 ?_).trans_lt (by decide)⟩
  have int := ((G.mem_group (disc v).one_mem).1 (G.I_le_hyper _ (mul_mem (G.proUnipotentIwahori_le _ p.2) (units_mem (G := G) z)))).2
  have small (c) : (u'.1.1 - 1) c b ∈ (disc v).pow 1 := by
    by_cases h : 0 < (G.wt c - G.wt b) ⬝ᵥ C.reg
    · exact ((G.mem_U _).1 q.1).2 c b (by rw [dotProduct_neg]; omega) ▸ zero_mem _
    · simpa only [Disc.gauge, h, ite_false] using! q.2.2 c b
  have : ((u.1 * (units G v z).1).1 * (u'.1.1 - 1)) a b ∈ (disc v).pow 1 := sum_mem fun c _ => (disc v).mul_mem (j := 0) (int a c) (small c)
  rwa [mul_sub, mul_one, Matrix.sub_apply, show (u.1 * (units G v z).1).1 a b = 0 by simp [units, toral, G.coe_torus, e], sub_zero] at this

theorem entry_cases {m κ : Type} [DecidableEq m] {wt : m → κ → ℤ} {S} {u : Matrix m m K} (h : ∀ a b, (u - 1) a b ≠ 0 → wt a - wt b ∈ AddSubsemigroup.closure S) (a b) :
    u a b = 0 ∨ wt a - wt b ∈ AddSubmonoid.closure S := or_iff_not_imp_left.2 fun ne => by
  obtain rfl | e := eq_or_ne a b
  exacts [by simp, (AddSubsemigroup.closure_le (S := (AddSubmonoid.closure S).1)).2 AddSubmonoid.subset_closure (h a b (by simpa [e]))]

variable (G v) in
theorem isCover_id : IsCover (.id (G.points K)) where
  block := ⟨id, Function.injective_id, fun _ _ _ => rfl, fun i => by
    by_contra! h
    simpa [G.coord_E] using G.coord_eq_zero (R := ℚ) (C.simple i) (X := intMap ℚ (G.E (C.simple i))) fun a b e => (h a b (eq_add_of_sub_eq' e)).elim⟩
  auto γ := ⟨1, γ, fun _ => twist_one⟩
  comm x _ := ⟨x, rfl⟩
  compact := ⟨_, isCompact_iwahoriSubgroup, isOpen_iwahoriSubgroup⟩

theorem _root_.ArthurParameters.Chevalley.Decay.ramanujan (h : G.Decay) : G.Ramanujan := fun E _ _ v m _ _ H _ _ _ π irr weak ⟨_, _, nontrivial, ne, scales⟩ ⟨f, z, fix⟩ => by
  obtain ⟨c, d, decay⟩ := h E v
  rw [G.eq_measure m, isWeaklyIn_iff] at weak
  exact (isCover_id G v).isTempered irr weak (fun χ g => by rw [MonoidHom.comp_id]; exact decays_auto decay χ g)
    ⟨f, z, fun k m => fix k (iwahori_le_integral₂ m) fun a b => let ⟨_, p, q⟩ := exists_unipotent m; (entry_cases p.2 a b).imp_left (q a b)⟩ nontrivial ne
    fun α p c => scales _ _ (isUnipotent_root p c) fun _ _ _ => root_entry p c

section
variable {κ m : Type} [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m] {D : Datum C κ} (S : Split D m) (G)

theorem proj_twist (z : κ → Kˣ) (x) : S.proj G (twist _ (fun i => char (D.root i) z) x) = S.tor z * S.proj G x * (S.tor z)⁻¹ := by
  have e (i) (c : K) : (S.proj G (root _ (C.simple i) c)).1.1 = Chevalley.exp (S.e i) c := by
    ext; rw [S.proj_apply, root, Chevalley.coe_x, Chevalley.E_simple]; simp [Split.cover, exp_blocks (S.divided_e i) (G.divided_e i)]
  have f (i) (c : K) : (S.proj G (root _ (-C.simple i) c)).1.1 = Chevalley.exp (S.f i) c := by
    ext; rw [S.proj_apply, root, Chevalley.coe_x, Chevalley.E_neg_simple]; simp [Split.cover, exp_blocks (S.divided_f i) (G.divided_f i)]
  let L := MonoidHom.eqLocus ((S.proj G).comp (twist _ fun i => char (D.root i) z)) ((MulAut.conj (S.tor z)).toMonoidHom.comp (S.proj G))
  change x ∈ L; refine (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 ((S.cover G).points_le (H := L.map (Subgroup.subtype _)) (fun i c => ⟨⟨root _ _ c, ?_, rfl⟩, root _ _ c, ?_, rfl⟩) x.2)
  all_goals refine eq_mul_inv_of_mul_eq (Subtype.ext (Units.ext ?_)); simp only [MonoidHom.comp_apply, twist_root, Subgroup.coe_mul, Units.val_mul, e, f, S.coe_tor]
  · simp [S.torus_mul_e]
  · simp [S.torus_mul_f, show KatoIdentity.coef C (-C.A i) = -Pi.single i 1 by simpa [neg_vecMul] using! KatoIdentity.coef_vecMul (C := C) (-Pi.single i 1)]

variable (v)

theorem exists_entry (i) : ∃ a b, S.e i a b ≠ 0 := by
  by_contra! h
  simpa [D.pairing] using S.mem_of_wt (LinearMap.ker ((dotProductBilin ℤ ℤ).flip (D.coroot i)))
    (fun a => by simpa [mul_apply, h] using congr($(S.lie i i) a a).symm) (D.root i)

theorem isBlock_proj : IsBlock ((S.points K).subtype.comp (S.proj G)) .inl := ⟨Sum.inl_injective, fun _ _ _ => rfl, fun i => by
  obtain ⟨a, b, ne⟩ := exists_entry S i
  exact ⟨a, b, (S.cover G).wt_e i (.inl a) (.inl b) ne⟩⟩

section
variable {R : Type} [CommRing R]

theorem continuous_tor [TopologicalSpace R] [IsTopologicalRing R] : Continuous (S.tor (R := R)) :=
  have c : Continuous fun z : κ → Rˣ => (S.tor z).1.1 :=
    .matrix_diagonal (continuous_pi fun a => Units.continuous_val.comp (by fun_prop : Continuous fun z : κ → Rˣ => ∏ k, z k ^ S.wt a k))
  continuous_induced_rng.2 (Units.continuous_iff.2 ⟨c, (c.comp continuous_inv).congr fun z => by simp only [Function.comp_apply, map_inv]; rfl⟩)

def entriesIn (A : Subring R) := (A.matrix (n := m)).toSubmonoid.units.subgroupOf (S.points R)

theorem tor_mem {A : Subring R} {z} {u : (S.cover G).points R} (p : u.1 ∈ (S.cover G).U R C.reg) (mem : S.tor z * S.proj G u ∈ entriesIn S A) :
    S.tor z ∈ entriesIn S A ∧ ∀ k, z k ∈ A.toSubmonoid.units := by
  have one {u : (S.cover G).points R} (p : u.1 ∈ (S.cover G).U R C.reg) (a) : (S.proj G u).1.1 a a = 1 := (((S.cover G).mem_U _).1 p).2.diag (.inl a)
  have unit (a) : char (S.wt a) z ∈ A.toSubmonoid.units := by
    have p' : (S.tor z * S.proj G u).1.1 a a ∈ A := mem.1 a a
    have q : (S.tor z * S.proj G u)⁻¹.1.1 a a ∈ A := mem.2 a a
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv] at q
    simp only [Subgroup.coe_mul, Units.val_mul, S.coe_tor, S.coe_torus, diagonal_mul, mul_diagonal, one p, one (u := u⁻¹) (inv_mem p), one_mul, mul_one] at p' q
    exact ⟨p', by rwa [map_inv] at q⟩
  have diag {z} (h : ∀ a, char (S.wt a) z ∈ A.toSubmonoid.units) (a b) : (S.tor z).1.1 a b ∈ A := by
    rw [S.coe_tor, S.coe_torus, diagonal_apply]; split_ifs; exacts [(h a).1, zero_mem _]
  exact ⟨⟨diag unit, by simpa only [map_inv] using! diag (z := z⁻¹) (by simpa using unit)⟩, fun k => Set.mem_of_eq_of_mem (s := A.toSubmonoid.units) (Chevalley.char_single z k).symm
    (S.mem_of_wt (A.toSubmonoid.units.toAddSubgroup.comap (Chevalley.charHom z)).toIntSubmodule unit _)⟩

theorem iwasawa {A : Type} [CommRing A] [Algebra A R] (Δ : Disc A R) [Δ.IsField] (x : S.points R) :
    ∃ z u k, u.1 ∈ (S.cover G).U R C.reg ∧ k.1 ∈ (S.cover G).hyper Δ ∧ x = S.tor z * S.proj G u * S.proj G k := by
  obtain ⟨z, s, rfl⟩ := S.exists_factors G x
  obtain ⟨ξ, u, p, k, q, e⟩ := ((S.cover G).iwasawa C.reg Δ C.isRegular_reg ((S.cover G).points_le_scheme s.2)).exists
  let t : (S.cover G).points R := ⟨_, (S.cover G).cochar_mem ξ Δ.τ⟩
  lift u to (S.cover G).points R using (S.cover G).U_le_points _ p
  refine ⟨z * (Δ.τ ^ (∑ i, ξ i • D.coroot i) ·), t⁻¹ * u * t⁻¹⁻¹, (u * t)⁻¹ * s, (S.cover G).conj_mem_U _ (inv_mem ?_) p, by simpa [e, t, mul_assoc] using q, by
    rw [map_mul S.tor, ← S.proj_cochar G ξ Δ.τ]; simp [t, mul_assoc]⟩
  simpa only [t, Chevalley.cochar_eq] using (S.cover G).torus_mem_P ..

end

theorem proj_mem_over {u} : S.proj G u ∈ entriesIn S (O).toSubring ↔ u ∈ (S.cover G).integral v := by
  refine ⟨fun mem => ?_, fun q => ⟨fun a b => ((S.cover G).mem_integral_iff v).1 q (.inl a) (.inl b), fun a b => ((S.cover G).mem_integral_iff v).1 (inv_mem q) (.inl a) (.inl b)⟩⟩
  obtain ⟨a, l, b, r, e⟩ := IsBlock.exists_shift u
  have bdd : Bdd 1 (S.proj G u).1 := fun a b => ⟨Valued.toNormedField.norm_le_one_iff.2 (mem.1 a b), Valued.toNormedField.norm_le_one_iff.2 (mem.2 a b)⟩
  have := (isBlock_proj G v S).shift_le (k := 0) (x := u) (by rwa [pow_zero])
  generalize (loc u).shift = μ at e this
  rw [show μ = 0 from eq_zero_of_mulVec_eq_zero C.finite.det_pos.ne' (funext fun i => abs_nonpos_iff.1 (this i)), Chevalley.cochar_zero] at e
  rw [← mul_mem_cancel_left l, ← mul_mem_cancel_right r, show a * u * b = 1 from Subtype.ext e]; exact one_mem _

include G in
theorem exists_compact : ∃ J : Subgroup (S.points K), IsCompact (J : Set (S.points K)) ∧ IsOpen (J : Set (S.points K)) := by
  have o : IsOpen (entriesIn S (O).toSubring : Set (S.points K)) :=
    (Submonoid.isOpen_units (U := ((O).toSubring.matrix (n := m)).toSubmonoid) (Valued.isOpen_valuationSubring K).matrix).preimage continuous_subtype_val
  have c : Continuous (S.proj G (R := K)) := continuous_induced_rng.2 (isBlock_proj G v S).continuous
  have t := (isCompact_univ_pi fun _ : κ => Submonoid.units_isCompact (S := (O).toSubring.toSubmonoid) (Arithmetic.isCompact_integers v)).image (continuous_tor S)
  refine ⟨_, (t.mul (((S.cover G).isCompact_integral v).image c)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) fun x mem => ?_, o⟩
  obtain ⟨z, u, k, p, q, e⟩ := iwasawa G S (disc v) x
  replace q := ((S.cover G).mem_integral_hyper v).2 q
  rw [SetLike.mem_coe, e, mul_mem_cancel_right ((proj_mem_over G v S).2 q)] at mem
  obtain ⟨a, b⟩ := tor_mem G S p mem
  rw [mul_mem_cancel_left a, proj_mem_over] at mem
  rw [e, mul_assoc, ← map_mul]
  exact Set.mul_mem_mul (Set.mem_image_of_mem _ fun k _ => b k) (Set.mem_image_of_mem _ (mul_mem mem q))

theorem isCover_proj : IsCover (S.proj G (R := K)) :=
  have key (γ : S.points K) : ∃ χ g, ∀ x, S.proj G (auto _ χ g x) = γ * S.proj G x * γ⁻¹ := by
    obtain ⟨z, g, rfl⟩ := S.exists_factors G γ
    exact ⟨_, g, fun x => (proj_twist G S z _).trans (by simp [mul_assoc])⟩
  have : (S.proj G (R := K)).range.Normal := ⟨fun _ ⟨x, e⟩ γ => let ⟨_, _, h⟩ := key γ; ⟨_, e ▸ h x⟩⟩
  ⟨⟨_, isBlock_proj G v S⟩, key, Subgroup.Normal.quotient_commutative_iff_commutator_le.1 ⟨⟨QuotientGroup.forall_mk.2 fun x => QuotientGroup.forall_mk.2 fun y => by
    obtain ⟨⟨z, g, rfl⟩, z', g', rfl⟩ := And.intro (S.exists_factors G x) (S.exists_factors G y)
    rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨g, rfl⟩), QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨g', rfl⟩)]
    exact ((Commute.all z z').map S.tor).map (QuotientGroup.mk' _)⟩⟩, exists_compact G v S⟩

theorem decays_split {c d} (h : Decays (forms (S.cover G) v) c d) (μ : Measure (S.Space E)) [SigmaFinite μ] [SMulInvariantMeasure (S.points 𝔸[E]) _ μ] (χ g) :
    Decays ((regular (S.points 𝔸[E]) μ).comp (((S.place v).comp (S.proj G)).comp (auto _ χ g))) |c| d := by
  replace h : Decays (forms (S.cover G) v) |c| d := fun f s x => (h f s x).trans (by grw [← le_abs_self])
  refine decays_of_fibres (B := (S.cover G).points 𝔸[E]) (μ := (S.cover G).measure E) ?_ (abs_nonneg c) fun F F' p q lt => ?_
  · have : Continuous (((S.place v).comp (S.proj G)).comp (auto _ χ g)) :=
      (((S.continuous_proj G).comp ((S.cover G).continuous_place v)).comp continuous_auto).congr fun _ => S.place_proj ..
    exact ((this.comp continuous_snd).inv.smul continuous_fst).measurable
  obtain ⟨k, -, a, comm, lt⟩ := S.exists_fibre G v μ p q lt
  obtain ⟨χ', g', e⟩ := (isCover_proj G v S).auto k⁻¹
  refine ⟨(S.place v k • a • S.orbitMap G ·), ((S.cover G).place v).comp (auto _ (χ' * χ) (twist _ χ⁻¹ g' * g)),
    (measurable_const_smul _).comp ((measurable_const_smul a).comp (S.measurable_orbitMap G)), fun s y => ?_, by rw [← MonoidHom.comp_assoc]; exact decays_auto h _ _, lt⟩
  simp only [MonoidHom.comp_apply]
  rw [show auto _ (χ' * χ) (twist _ χ⁻¹ g' * g) s = auto _ χ' g' (auto _ χ g s) by simp [auto_apply, mul_assoc], S.orbitMap_smul, S.place_proj, smul_smul a, (comm _).eq, e,
    mul_smul, smul_smul (S.place v k), smul_smul _ (S.place v k), ← map_mul, ← map_mul]
  congr 2; group

include G in
theorem ramanujan_of_cover (h : (S.cover G).Decay) : S.Ramanujan := fun E _ _ v μ _ _ _ _ _ _ _ irr weak ⟨_, _, nontrivial, ne, scales⟩ ⟨f, z, fix⟩ =>
  let ⟨_, _, decay⟩ := h E v
  (isCover_proj G v S).isTempered irr ((isWeaklyIn_iff _).1 weak) (decays_split G v S decay μ)
    ⟨f, z, fun _ m => fix _ ((S.proj_mem_integral G v).2 (iwahori_le_integral₂ m)) fun a b =>
      let ⟨_, p, q⟩ := exists_unipotent m; (entry_cases (S.isUnipotent_proj G p).2 a b).imp_left (q (.inl a) (.inl b))⟩ nontrivial ne
    fun _ p c => scales _ _ (S.isUnipotent_proj G (isUnipotent_root p c)) fun _ a b e =>
      root_entry (G := S.cover G) (a := .inl a) (b := .inl b) p c (funext fun _ => by simp [Split.cover, e, D.pairing])

end

theorem _root_.ArthurParameters.Ramified.theoremF_of_decay
    (h : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n), G.Decay) : GenericIwahoriTemperedness := fun _ _ _ _ _ _ C =>
  ⟨fun G => (h G).ramanujan, fun _ _ _ S => by classical exact ramanujan_of_cover C.standard S (h _)⟩

end ArthurParameters.Ramified.Tempered
