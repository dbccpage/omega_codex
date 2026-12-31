import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.TensorRepresentation
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic
@[to_additive addRelIndex_eq]
theorem relIndex_eq {G : Type} [Group G] (H I : Subgroup G) {κ : Type} (x : κ → G) (xI : ∀ i, x i ∈ I)
    (dec : ∀ j ∈ I, ∃ i, j * (x i)⁻¹ ∈ H) (uniq : ∀ i i', x i * (x i')⁻¹ ∈ H → i = i') :
    H.relIndex I = Nat.card κ := by
  refine (Nat.card_congr (Equiv.ofBijective (fun i => ((⟨(x i)⁻¹, inv_mem (xI i)⟩ : I) : I ⧸ H.subgroupOf I))
    ⟨fun i i' e => uniq _ _ (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e), fun c => ?_⟩)).symm
  obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨i, hi⟩ := dec _ (inv_mem j.2)
  exact ⟨i, (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hi)).symm⟩
section rep
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V X : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] {π : Representation ℂ G V} {I : Subgroup G} (hs : Smooth π) (hI : IsCompact (I : Set G))
theorem avg (H : Subgroup G) (h0 : H.relIndex I ≠ 0) (L : V →ₗ[ℂ] X) (w : V) {A B : X}
    (hA : ∀ j ∈ I, j ∈ H → L (π j w) = A) (hB : ∀ j ∈ I, j ∉ H → L (π j w) = B) :
    (H.relIndex I : ℂ) • L (ej hs hI w) = A + ((H.relIndex I : ℂ) - 1) • B := by
  classical
  let := Subgroup.fintypeOfIndexNeZero h0
  have c : (H.relIndex I : ℂ) = Fintype.card (I ⧸ H.subgroupOf I) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  have k : ∀ j ∈ I, L (π j (∑ c : I ⧸ H.subgroupOf I, π c.out.1 w)) = A + ((H.relIndex I : ℂ) - 1) • B := fun j hj => by
    have e : ∀ c : I ⧸ H.subgroupOf I, j * c.out.1 ∈ H ↔ c = ((⟨j, hj⟩ : I)⁻¹ : I) := fun c => by
      conv_rhs => rw [eq_comm, ← c.out_eq', QuotientGroup.eq]
      simp [Subgroup.mem_subgroupOf]
    simp only [map_sum, ← pi_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (((⟨j, hj⟩ : I)⁻¹ : I) : I ⧸ H.subgroupOf I)),
      hA _ (mul_mem hj (Subtype.prop _)) ((e _).2 rfl), Finset.sum_congr rfl fun c hc =>
      hB _ (mul_mem hj (Subtype.prop _)) ((e c).not.2 (Finset.ne_of_mem_erase hc)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), ← Nat.cast_smul_eq_nsmul ℂ, c, Finset.card_univ,
      Nat.cast_pred Fintype.card_pos]
  have k1 := k 1 (one_mem _)
  rw [map_one, Module.End.one_apply] at k1
  rw [← k1, ← master hs hI L _ fun j hj => (k j hj).trans k1.symm, map_sum, Finset.sum_congr rfl fun c _ =>
    ej_apply_translate hs hI (Subtype.prop c.out) w, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, c, Finset.card_univ]
def cj (I : Subgroup G) (g : G) : Subgroup G := I.comap (MulAut.conj g⁻¹).toMonoidHom
theorem mem_conjSubgroup_iff₁₀ {g h : G} : h ∈ cj I g ↔ g⁻¹ * h * g ∈ I := by simp [cj]
structure R1 (I : Subgroup G) where
  s : G
  X : Set G
  xI : ∀ x ∈ X, x ∈ I
  dec : ∀ j ∈ I, ∃ x ∈ X, s * (j * x⁻¹) * s⁻¹ ∈ I
  ss : s * s ∈ I
  un : ∀ x ∈ X, s * x * s⁻¹ ∉ I → ∃ y ∈ X, s * x * (s * y * s⁻¹)⁻¹ ∈ I
  op : IsOpen (I : Set G)
namespace R1
variable (R : R1 I)
def Q : ℕ := (cj I R.s⁻¹).relIndex I
include hI in
theorem Q_ne : R.Q ≠ 0 := by
  have := isCompact_iff_compactSpace.1 hI
  have o : IsOpen (((cj I R.s⁻¹).subgroupOf I : Subgroup I) : Set I) := by
    have : (((cj I R.s⁻¹).subgroupOf I : Subgroup I) : Set I) = (fun x : I => R.s * x.1 * R.s⁻¹) ⁻¹' I := by
      ext; simp [Subgroup.mem_subgroupOf, mem_conjSubgroup_iff₁₀]
    rw [this]; exact R.op.preimage (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen _ o
  exact Subgroup.index_ne_zero_of_finite
theorem es {h} (hh : R.s * h * R.s⁻¹ ∈ I) (w : V) : ej hs hI (π R.s (π h w)) = ej hs hI (π R.s w) := by
  rw [← ej_apply_translate hs hI hh (π R.s w), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem es' {j x} (h : R.s * (j * x⁻¹) * R.s⁻¹ ∈ I) (w : V) :
    ej hs hI (π R.s (π j w)) = ej hs hI (π R.s (π x w)) := by
  rw [show π j w = π (j * x⁻¹) (π x w) by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]]
  exact R.es hs hI h _
theorem average_reflection_average_eq (w : V) (h : ∀ x ∈ R.X, π (R.s * x * R.s⁻¹) w = w) :
    (R.Q : ℂ) • ej hs hI (π R.s (ej hs hI w)) = ej hs hI (π R.s w) + ((R.Q : ℂ) - 1) • ej hs hI w :=
  avg hs hI _ (R.Q_ne hI) (ej hs hI ∘ₗ π R.s) w (fun j _ hj => R.es hs hI (by simpa [mem_conjSubgroup_iff₁₀] using hj) w) fun j hj hn => by
    obtain ⟨x, a, b⟩ := R.dec j hj
    obtain ⟨y, c, d⟩ := R.un x a fun z => hn (by
      have := mul_mem b z
      simpa [mem_conjSubgroup_iff₁₀, mul_assoc] using this)
    rw [LinearMap.comp_apply, R.es' hs hI b, ← pi_mul, show R.s * x = (R.s * x * (R.s * y * R.s⁻¹)⁻¹) * (R.s * y * R.s⁻¹) by
      group, pi_mul, ej_apply_translate hs hI d, h y c]
theorem step (w : V) (h : ∀ x ∈ R.X, π x w = w) : ej hs hI (π R.s (ej hs hI w)) = ej hs hI (π R.s w) :=
  master hs hI (ej hs hI ∘ₗ π R.s) w fun j hj => by
    obtain ⟨x, a, b⟩ := R.dec j hj
    simp only [LinearMap.comp_apply, R.es' hs hI b, h x a]
theorem st {y : V} (hy : y ∈ fx π I) :
    (R.Q : ℂ) • ej hs hI (π R.s (ej hs hI (π R.s y))) = y + ((R.Q : ℂ) - 1) • ej hs hI (π R.s y) := by
  rw [R.average_reflection_average_eq hs hI (π R.s y) fun u e => by rw [← pi_mul, inv_mul_cancel_right, pi_mul, hy _ (R.xI u e)],
    ← pi_mul, hy _ R.ss, ej_eq_self_of_mem_fx hs hI hy]
theorem inj {y : V} (hy : y ∈ fx π I) (h : ej hs hI (π R.s y) = 0) : y = 0 := by
  simpa [h, eq_comm] using R.st hs hI hy
theorem bn {j} (hj : j ∈ I) : R.s * j * R.s ∈ I ∨ ∃ a ∈ I, ∃ b ∈ I, R.s * j * R.s = a * R.s * b := by
  obtain ⟨x, a, b⟩ := R.dec j hj
  by_cases z : R.s * x * R.s⁻¹ ∈ I
  · left; simpa [mul_assoc] using mul_mem (mul_mem b z) R.ss
  · obtain ⟨y, c, d⟩ := R.un x a z
    exact .inr ⟨_, mul_mem b d, y, R.xI y c, by group⟩
def P : Subgroup G where
  carrier := {g | g ∈ I ∨ ∃ a ∈ I, ∃ b ∈ I, g = a * R.s * b}
  one_mem' := .inl (one_mem _)
  inv_mem' := by
    rintro _ (h | ⟨a, ha, b, hb, rfl⟩)
    · exact .inl (inv_mem h)
    · exact .inr ⟨_, mul_mem (inv_mem hb) (inv_mem R.ss), _, inv_mem ha, by group⟩
  mul_mem' := by
    rintro _ _ (h | ⟨a, ha, b, hb, rfl⟩) (h' | ⟨c, hc, d, hd, rfl⟩)
    · exact .inl (mul_mem h h')
    · exact .inr ⟨_, mul_mem h hc, _, hd, by group⟩
    · exact .inr ⟨_, ha, _, mul_mem hb h', by group⟩
    · rcases R.bn (mul_mem hb hc) with e | ⟨x, hx, y, hy, e⟩
      · exact .inl (by simpa [mul_assoc] using mul_mem (mul_mem ha e) hd)
      · exact .inr ⟨_, mul_mem ha hx, _, mul_mem hy hd, by
          rw [show a * R.s * b * (c * R.s * d) = a * (R.s * (b * c) * R.s) * d by group, e]; group⟩
theorem reflection_fixes_add_smul_average {y : V} (hy : y ∈ fx π I) :
    π R.s (y + (R.Q : ℂ) • ej hs hI (π R.s y)) = y + (R.Q : ℂ) • ej hs hI (π R.s y) := by
  have hP : IsCompact (R.P : Set G) := by
    convert hI.union ((hI.prod hI).image (f := fun p : G × G => p.1 * R.s * p.2) (by fun_prop)) using 1
    ext g; simp [P, eq_comm, and_assoc]
  have u : y + (R.Q : ℂ) • ej hs hI (π R.s y) ∈ fx π I := add_mem hy (Submodule.smul_mem _ _ (ej_mem_fx _ _ _))
  have e : ej hs hI (π R.s (y + (R.Q : ℂ) • ej hs hI (π R.s y))) = y + (R.Q : ℂ) • ej hs hI (π R.s y) := by
    rw [map_add, map_add, map_smul, map_smul, R.st hs hI hy]; module
  generalize y + (R.Q : ℂ) • ej hs hI (π R.s y) = z at u e
  have := master hs hP (ej hs hI) z (by
    rintro _ (h | ⟨a, ha, b, hb, rfl⟩)
    · rw [u _ h]
    · rw [pi_mul, pi_mul, u _ hb, ej_apply_translate hs hI ha, e, ej_eq_self_of_mem_fx hs hI u])
  rw [ej_eq_self_of_mem_fx hs hI u, ej_eq_self_of_mem_fx hs hI fun j hj => ej_mem_fx hs hP z j (.inl hj)] at this
  rw [← this]; exact ej_mem_fx hs hP z _ (.inr ⟨1, one_mem _, 1, one_mem _, by simp⟩)
end R1
end rep
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
variable (v) in
def IsOddUnramifiedInvolution : Prop := ‖(2 : Fv F v)‖ = 1 ∧ ∃ δ : Fv F v, ‖δ‖ = 1 ∧ star δ = -δ
theorem completion_norm_sub_le₂ {x y : Fv F v} {c : ℝ} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_local a (by rwa [norm_neg])
theorem completion_norm_sub_lt {x y : Fv F v} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local a (by rwa [norm_neg])
theorem IsOddUnramifiedInvolution.herm (h : IsOddUnramifiedInvolution v) : ∃ p : Fv F v, ‖p‖ = (qv v)⁻¹ ∧ star p = p := by
  obtain ⟨h2, δ, d1, d2⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : Fv F v, ‖p‖ = (qv v)⁻¹ := ⟨_, by simpa using norm_unif_zpow v 1⟩
  by_cases e : ‖p + star p‖ = (qv v)⁻¹
  · exact ⟨_, e, by simp [add_comm]⟩
  refine ⟨δ * (p - star p), ?_, by simp [d2]; ring⟩
  rw [norm_mul, d1, one_mul]
  refine (completion_norm_sub_le₂ hp.le (by simp [hp])).eq_or_lt.resolve_right fun l => ?_
  have := norm_add_lt_of_lt_local ((norm_add_le_of_le_local hp.le (show ‖star p‖ ≤ _ by simp [hp])).lt_of_ne e) l
  rw [show p + star p + (p - star p) = 2 * p by ring, norm_mul, h2, one_mul, hp] at this
  exact this.false
variable (v) in
structure SkewResidueRepresentatives where
  κ : Type
  r : κ → Fv F v
  sk : ∀ i, star (r i) = -r i
  le : ∀ i, ‖r i‖ ≤ 1
  dec : ∀ c, star c = -c → ‖c‖ ≤ 1 → ∃ i, ‖c - r i‖ < 1
  uniq : ∀ i j, ‖r i - r j‖ < 1 → i = j
  card : ((Nat.card κ : ℝ) * Nat.card κ) = qv v
theorem card_residueClasses_eq_residueCard : (Nat.card (Rp v) : ℝ) = qv v := by simpa using (Rp_residue_representatives (v := v)).1
theorem IsOddUnramifiedInvolution.nonempty_skewResidueRepresentatives (h : IsOddUnramifiedInvolution v) : Nonempty (SkewResidueRepresentatives v) := by
  obtain ⟨h2, δ, d1, d2⟩ := h
  have d0 : δ ≠ 0 := fun z => by simp [z] at d1
  have t0 : (2 : Fv F v) ≠ 0 := two_ne_zero
  let O : AddSubgroup (Fv F v) := ⟨⟨⟨{x | ‖x‖ ≤ 1}, norm_add_le_of_le_local⟩, by simp⟩, by simp⟩
  let P : AddSubgroup (Fv F v) := ⟨⟨⟨{x | ‖x‖ < 1}, norm_add_lt_of_lt_local⟩, by simp⟩, by simp⟩
  let S := O ⊓ skewAdjoint (Fv F v)
  let r : S ⧸ P.addSubgroupOf S → Fv F v := fun c => c.out.1
  have dec : ∀ c, star c = -c → ‖c‖ ≤ 1 → ∃ i, ‖c - r i‖ < 1 := fun c a b => ⟨((⟨c, b, a⟩ : S) :), by
    have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' ((⟨c, b, a⟩ : S) : S ⧸ P.addSubgroupOf S))
    rw [sub_eq_neg_add]; exact this⟩
  have uniq : ∀ i j, ‖r i - r j‖ < 1 → i = j := fun i j e => by
    rw [← i.out_eq', ← j.out_eq', eq_comm, QuotientAddGroup.eq]; rw [sub_eq_neg_add] at e; exact e
  have sk : ∀ i, star (r i) = -r i := fun i => i.out.2.2
  refine ⟨⟨_, r, sk, fun i => i.out.2.1, dec, uniq, ?_⟩⟩
  rw [← card_residueClasses_eq_residueCard, ← Nat.cast_mul, ← Nat.card_prod, ← addRelIndex_eq P O (fun i : Rp v => i.1) (fun i => Rp_residue_representatives.2.1 _ i.2)
    (fun j hj => let ⟨a, b, c⟩ := Rp_residue_representatives.2.2.2 j hj; ⟨⟨a, b⟩, by rw [← sub_eq_add_neg]; exact c⟩)
    (fun i j e => Subtype.ext (Rp_residue_representatives.2.2.1 _ i.2 _ j.2 (by rw [sub_eq_add_neg]; exact e))),
    addRelIndex_eq P O (fun p : _ × _ => r p.1 + δ * r p.2)
      (fun p => norm_add_le_of_le_local p.1.out.2.1 (by rw [norm_mul, d1, one_mul]; exact p.2.out.2.1)) (fun x hx => ?_) fun p q e => ?_]
  · have hx : ‖x‖ ≤ 1 := hx
    obtain ⟨i, hi⟩ := dec ((x - star x) / 2) (by simp; ring) (by simpa [h2] using completion_norm_sub_le₂ hx (by simpa using hx))
    obtain ⟨j, hj⟩ := dec ((x + star x) / 2 / δ) (by simp [d2]; ring) (by simpa [h2, d1] using norm_add_le_of_le_local hx (by simpa using hx))
    refine ⟨(i, j), show ‖x + -(r i + δ * r j)‖ < 1 from ?_⟩
    have : x + -(r i + δ * r j) = ((x - star x) / 2 - r i) + δ * ((x + star x) / 2 / δ - r j) := by field_simp; ring
    rw [this]; exact norm_add_lt_of_lt_local hi (by rw [norm_mul, d1, one_mul]; exact hj)
  · have e : ‖r p.1 + δ * r p.2 + -(r q.1 + δ * r q.2)‖ < 1 := e
    have s : star (r p.1 + δ * r p.2 + -(r q.1 + δ * r q.2)) = -(r p.1 - r q.1) + δ * (r p.2 - r q.2) := by
      simp only [star_add, star_neg, star_mul', sk, d2]; ring
    have e' : ‖star (r p.1 + δ * r p.2 + -(r q.1 + δ * r q.2))‖ < 1 := by rwa [norm_star]
    have a := completion_norm_sub_lt e e'
    have b := norm_add_lt_of_lt_local e e'
    rw [s] at a b
    refine Prod.ext (uniq _ _ ?_) (uniq _ _ ?_)
    · rw [← one_mul ‖_‖, ← h2, ← norm_mul]; convert a using 2; ring
    · rw [show ‖r p.2 - r q.2‖ = ‖δ * (2 * (r p.2 - r q.2))‖ by rw [norm_mul, norm_mul, d1, h2, one_mul, one_mul]]
      convert b using 2; ring
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def mu (β : Blocks n) : Fin n → ℤ := fun a => (β.blk a : ℤ)
abbrev OppositeUnipotentRadical₂ (β : Blocks n) : Subgroup (GL (Fin n) (Fv F v)) := unipotentRadicalGL (mu β) (Fv F v)
theorem mem_blockParabolic_of_leviComponent {β : Blocks n} {l} {p : GL (Fin n) (Fv F v)} (h : β.HasLeviComponent l p) : p ∈ weightParabolicGL v (-mu β) :=
  mem_weightParabolicGL.2 fun a b e => h.1 a b (by
    simp only [Pi.neg_apply, mu, neg_lt_neg_iff] at e; rw [Fin.lt_def]; omega)
theorem exists_leviComponent_of_mem_blockParabolic {β : Blocks n} {p : GL (Fin n) (Fv F v)} (hp : p ∈ weightParabolicGL v (-mu β)) : ∃ l, β.HasLeviComponent l p :=
  Blocks.exists_hasLeviComponent fun a b e => mem_weightParabolicGL.1 hp a b (by
    simp only [Pi.neg_apply, mu, neg_lt_neg_iff]; rw [Fin.lt_def] at e; omega)
theorem eq_one_of_mem_parabolic_inter {β : Blocks n} {l} {p : GL (Fin n) (Fv F v)} (h : β.HasLeviComponent l p) (hp : p ∈ OppositeUnipotentRadical₂ β) : p = 1 :=
  rad_opp hp (mem_blockParabolic_of_leviComponent h)
theorem fac {β : Blocks n} {m : ℕ} (hm : 0 < m) {j : GL (Fin n) (Fv F v)} (hj : j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) :
    ∃ l p u, β.HasLeviComponent l p ∧ p ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ u ∈ OppositeUnipotentRadical₂ β ∧ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ j = p * u := by
  obtain ⟨u, ⟨hu1, hu2⟩, p, ⟨hp1, hp2⟩, e⟩ :=
    (glD v (Fin n)).iwahori (μ := mu β) hm (AddSubgroup.mem_top _) (j := j⁻¹) (inv_mem hj)
  obtain ⟨l, hl⟩ := exists_leviComponent_of_mem_blockParabolic (β := β) (inv_mem hp1 : p⁻¹ ∈ weightParabolicGL v (-mu β))
  exact ⟨l, p⁻¹, u⁻¹, hl, inv_mem hp2, inv_mem hu1, inv_mem hu2, by rw [← inv_inv j, e]; group⟩
variable (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ)
def chi (l : G4.LL 𝔣) : ℂ := ∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.β.rho i)
def Eqv (φ : GL (Fin n) (Fv F v) → 𝔣.Y) : Prop :=
  ∀ l p g, 𝔣.β.HasLeviComponent l p → φ (p * g) = chi 𝔣 z l • G4.dl 𝔣 l (φ g)
def Sup (φ : GL (Fin n) (Fv F v) → 𝔣.Y) : Prop :=
  ∀ g, φ g ≠ 0 → ∃ l p u, 𝔣.β.HasLeviComponent l p ∧ u ∈ OppositeUnipotentRadical₂ 𝔣.β ∧ g = p * u
variable {𝔣 z}
theorem eqv_of_mem {φ} (h : φ ∈ 𝔣.InducedFamilySpace z) : Eqv 𝔣 z φ := (Fam.mem_Pi.1 h).2
theorem chi_mul (l l' : G4.LL 𝔣) : chi 𝔣 z (l * l') = chi 𝔣 z l * chi 𝔣 z l' := by
  simp only [chi, Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), Finset.prod_mul_distrib]
theorem chi_ne (l : G4.LL 𝔣) : chi 𝔣 z l ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
  rw [Ne, Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero, norm_eq_zero]
  exact fun h => ((Matrix.isUnit_iff_isUnit_det _).1 (l i).isUnit).ne_zero h.1
theorem chi_K {l : G4.LL 𝔣} (h : ∀ i, l i ∈ IntegralGLSubgroup v (𝔣.β.B i)) : chi 𝔣 z l = 1 :=
  Finset.prod_eq_one fun i _ => by rw [norm_det_integralGLSubgroup (h i)]; simp
theorem uniq {φ} (he : Eqv 𝔣 z φ) (hs : Sup 𝔣 φ) (h0 : ∀ u ∈ OppositeUnipotentRadical₂ 𝔣.β, φ u = 0) : φ = 0 := funext fun g => by
  by_contra h
  obtain ⟨l, p, u, hl, hu, rfl⟩ := hs g h
  exact h (by rw [he l p u hl, h0 u hu, map_zero, smul_zero]; rfl)
open Classical in
theorem support_and_restriction_of_principalCongruence {φ : GL (Fin n) (Fv F v) → 𝔣.Y} {m : ℕ} (hm : 0 < m) (he : Eqv 𝔣 z φ)
    (hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ)
    (hs : ∀ g, φ g ≠ 0 → ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j) :
    Sup 𝔣 φ ∧ ∀ u ∈ OppositeUnipotentRadical₂ 𝔣.β, φ u = if u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m then φ 1 else 0 := by
  classical
  refine ⟨fun g hg => ?_, fun u hu => ?_⟩
  · obtain ⟨l, p, j, hl, hj, rfl⟩ := hs g hg
    obtain ⟨l', p', u, hl', -, hu, -, rfl⟩ := fac (β := 𝔣.β) hm hj
    exact ⟨l * l', p * p', u, hl.mul hl', hu, by rw [mul_assoc]⟩
  · split_ifs with h
    · simpa [rt] using congrFun (hK u h) 1
    · by_contra h'
      obtain ⟨l, p, j, hl, hj, e⟩ := hs u h'
      obtain ⟨l', p', u', hl', -, hu', hu'', rfl⟩ := fac (β := 𝔣.β) hm hj
      have : p * p' = 1 := eq_one_of_mem_parabolic_inter (hl.mul hl') (by
        have : p * p' = u * u'⁻¹ := by rw [e]; group
        rw [this]; exact mul_mem hu (inv_mem hu'))
      exact h (by rw [e, ← mul_assoc, this, one_mul]; exact hu'')
end UnitaryLift.BlockParabolicSections
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem leviBlock_mem_principalCongruenceSubgroup {β : Blocks n} {m : ℕ} {l} {p : GL (Fin n) (Fv F v)} (h : β.HasLeviComponent l p)
    (hp : p ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) (i) : l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) m := by
  refine mem_principalCongruenceSubgroupGL.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · have := (mem_principalCongruenceSubgroupGL.1 hp).1 a.1 b.1
    rw [Matrix.sub_apply, h.2 i a b, Matrix.one_apply] at this
    simp only [Subtype.coe_inj] at this
    rwa [Matrix.sub_apply, Matrix.one_apply]
  · have := (mem_principalCongruenceSubgroupGL.1 hp).2 a.1 b.1
    rw [Matrix.sub_apply, h.inv.2 i a b, Matrix.one_apply] at this
    simp only [Subtype.coe_inj] at this
    rwa [Matrix.sub_apply, Matrix.one_apply]
variable (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ)
open Classical in
def f0 (m : ℕ) (w : 𝔣.Y) (g : GL (Fin n) (Fv F v)) : 𝔣.Y :=
  if h : ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j then chi 𝔣 z h.choose • G4.dl 𝔣 h.choose w
  else 0
variable {𝔣 z} {m : ℕ} {w : 𝔣.Y}
theorem f0_key (hw : ∀ l : G4.LL 𝔣, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (𝔣.β.B i) m) → G4.dl 𝔣 l w = w) {l q j}
    (hl : 𝔣.β.HasLeviComponent l q) (hj : j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) : f0 𝔣 z m w (q * j) = chi 𝔣 z l • G4.dl 𝔣 l w := by
  have h : ∃ l p j', 𝔣.β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ q * j = p * j' := ⟨l, q, j, hl, hj, rfl⟩
  rw [f0, dif_pos h]
  obtain ⟨p', j', hl', hj', e⟩ := h.choose_spec
  have hk : q⁻¹ * p' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
    have : q⁻¹ * p' = j * j'⁻¹ := by
      rw [show p' = q * j * j'⁻¹ by rw [e, mul_inv_cancel_right]]; group
    rw [this]; exact mul_mem hj (inv_mem hj')
  have hK := leviBlock_mem_principalCongruenceSubgroup (hl.inv.mul hl') hk
  calc chi 𝔣 z h.choose • G4.dl 𝔣 h.choose w
      = chi 𝔣 z (l * (l⁻¹ * h.choose)) • G4.dl 𝔣 (l * (l⁻¹ * h.choose)) w := by rw [mul_inv_cancel_left]
    _ = _ := by
      rw [chi_mul, map_mul, Module.End.mul_apply, hw _ hK, chi_K (fun i => principalCongruenceSubgroupGL_le₄ m (hK i)), mul_one]
theorem f0_one (hw : ∀ l : G4.LL 𝔣, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (𝔣.β.B i) m) → G4.dl 𝔣 l w = w) :
    f0 𝔣 z m w 1 = w := by
  have := f0_key (z := z) hw (Blocks.HasLeviComponent.one (β := 𝔣.β)) (one_mem (PrincipalCongruenceSubgroupGL v (Fin n) m))
  rw [mul_one, chi_K (fun i => one_mem _)] at this
  rw [this, one_smul]; exact congrArg (· w) (map_one (G4.dl 𝔣))
theorem f0_fix (hw : ∀ l : G4.LL 𝔣, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (𝔣.β.B i) m) → G4.dl 𝔣 l w = w) :
    ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (f0 𝔣 z m w) = f0 𝔣 z m w := fun j hj => funext fun g => by
  show f0 _ _ m w (g * j) = _
  by_cases h : ∃ l p j', 𝔣.β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j'
  · obtain ⟨l, p, j', hl, hj', rfl⟩ := h
    rw [mul_assoc, f0_key hw hl (mul_mem hj' hj), f0_key hw hl hj']
  · have h' : ¬ ∃ l p j', 𝔣.β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g * j = p * j' :=
      fun ⟨l, p, j', hl, hj', e⟩ =>
        h ⟨l, p, j' * j⁻¹, hl, mul_mem hj' (inv_mem hj), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
    simp only [f0, dif_neg h, dif_neg h']
theorem f0_supp (g) (h : f0 𝔣 z m w g ≠ 0) :
    ∃ l p j, 𝔣.β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j := by
  by_contra h'
  exact h (by simp only [f0, dif_neg h'])
theorem f0_mem (hw : ∀ l : G4.LL 𝔣, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (𝔣.β.B i) m) → G4.dl 𝔣 l w = w) :
    f0 𝔣 z m w ∈ 𝔣.InducedFamilySpace z := by
  refine Fam.mem_Pi.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, f0_fix hw⟩, fun l q g hq => ?_⟩
  show f0 𝔣 z m w (q * g) = chi 𝔣 z l • G4.dl 𝔣 l (f0 𝔣 z m w g)
  by_cases h : ∃ l p j', 𝔣.β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j'
  · obtain ⟨l', p, j', hl', hj', rfl⟩ := h
    rw [← mul_assoc, f0_key hw (hq.mul hl') hj', f0_key hw hl' hj', chi_mul, map_mul,
      Module.End.mul_apply, map_smul, smul_smul]
  · have h' : ¬ ∃ l p j', 𝔣.β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ q * g = p * j' :=
      fun ⟨l', p, j', hl', hj', e⟩ =>
        h ⟨l⁻¹ * l', q⁻¹ * p, j', hq.inv.mul hl', hj', by rw [mul_assoc, ← e, inv_mul_cancel_left]⟩
    simp only [f0, dif_neg h, dif_neg h', map_zero, smul_zero]
end UnitaryLift.BlockParabolicSections
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ}
  (A : Submodule ℂ (GL (Fin n) (Fv F v) → 𝔣.Y))
open Classical in
def P (y : 𝔣.Y) (E : GL (Fin n) (Fv F v) → Prop) : Prop :=
  ∃ φ ∈ A, Sup 𝔣 φ ∧ ∀ u ∈ OppositeUnipotentRadical₂ 𝔣.β, φ u = if E u then y else 0
variable {A} {y y' : 𝔣.Y} {E E' : GL (Fin n) (Fv F v) → Prop}
theorem P_false : P A y fun _ => False := ⟨0, zero_mem _, fun g h => absurd rfl h, fun u _ => by simp⟩
theorem P_zero : P A 0 E := ⟨0, zero_mem _, fun g h => absurd rfl h, fun u _ => by simp⟩
theorem P_congr (he : ∀ u ∈ OppositeUnipotentRadical₂ 𝔣.β, E u ↔ E' u) (h : P A y E) : P A y E' := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  exact ⟨φ, hφ, hs, fun u hu => by rw [hr u hu]; simp only [he u hu]⟩
theorem Sup.add {φ φ' : GL (Fin n) (Fv F v) → 𝔣.Y} (h : Sup 𝔣 φ) (h' : Sup 𝔣 φ') : Sup 𝔣 (φ + φ') :=
  fun g hg => by
    by_cases h1 : φ g = 0
    · exact h' g (by simpa [h1] using hg)
    · exact h g h1
theorem P_add (h : P A y E) (h' : P A y' E) : P A (y + y') E := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  obtain ⟨φ', hφ', hs', hr'⟩ := h'
  exact ⟨φ + φ', add_mem hφ hφ', hs.add hs', fun u hu => by
    rw [Pi.add_apply, hr u hu, hr' u hu]; split_ifs <;> simp⟩
theorem P_smul (c : ℂ) (h : P A y E) : P A (c • y) E := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  exact ⟨c • φ, A.smul_mem c hφ, fun g hg => hs g fun e => hg (by simp [e]), fun u hu => by
    rw [Pi.smul_apply, hr u hu]; split_ifs <;> simp⟩
theorem P_union (h : P A y E) (h' : P A y E') (hd : ∀ u ∈ OppositeUnipotentRadical₂ 𝔣.β, E u → ¬ E' u) :
    P A y fun u => E u ∨ E' u := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  obtain ⟨φ', hφ', hs', hr'⟩ := h'
  refine ⟨φ + φ', add_mem hφ hφ', hs.add hs', fun u hu => ?_⟩
  rw [Pi.add_apply, hr u hu, hr' u hu]
  by_cases e : E u
  · simp [e, hd u hu e]
  · by_cases e' : E' u <;> simp [e, e']
variable (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A) (hAe : ∀ φ ∈ A, Eqv 𝔣 z φ)
include hA
theorem property_mul_right_of_mem_oppositeRadical (h : P A y E) {c} (hc : c ∈ OppositeUnipotentRadical₂ 𝔣.β) : P A y fun u => E (u * c) := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  refine ⟨rt c φ, hA c φ hφ, fun g hg => ?_, fun u hu => hr (u * c) (mul_mem hu hc)⟩
  obtain ⟨l, p, u, hl, hu, e⟩ := hs (g * c) hg
  exact ⟨l, p, u * c⁻¹, hl, mul_mem hu (inv_mem hc), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
include hAe in
theorem P_conj (h : P A y E) {l p} (hl : 𝔣.β.HasLeviComponent l p) (hp : p ∈ weightLeviGL v (mu 𝔣.β)) :
    P A (chi 𝔣 z l • G4.dl 𝔣 l y) fun u => E (p⁻¹ * u * p) := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  have hp1 : p ∈ weightParabolicGL v (mu 𝔣.β) := (Subgroup.mem_inf.1 hp).1
  refine ⟨rt p φ, hA p φ hφ, fun g hg => ?_, fun u hu => ?_⟩
  · obtain ⟨l', q, u, hl', hu, e⟩ := hs (g * p) hg
    exact ⟨l' * l⁻¹, q * p⁻¹, p * u * p⁻¹, hl'.mul hl.inv, par_norm hp1 hu, by
      rw [show g = g * p * p⁻¹ by group, e]; group⟩
  · have hu' : p⁻¹ * u * p ∈ OppositeUnipotentRadical₂ 𝔣.β := by simpa using par_norm (inv_mem hp1) hu
    show φ (u * p) = _
    rw [show u * p = p * (p⁻¹ * u * p) by group, hAe φ hφ l p _ hl, hr _ hu']
    split_ifs <;> simp
theorem P_cosets (H : Subgroup (GL (Fin n) (Fv F v))) (hH : ∀ u ∈ H, u ∈ OppositeUnipotentRadical₂ 𝔣.β) (h : P A y (· ∈ H))
    (S : Finset (GL (Fin n) (Fv F v))) (hS : ∀ c ∈ S, c ∈ OppositeUnipotentRadical₂ 𝔣.β) :
    P A y fun u => ∃ c ∈ S, u * c⁻¹ ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact P_congr (fun u _ => by simp) P_false
  | insert c S hc ih =>
    have ih := ih fun c' h' => hS c' (Finset.mem_insert_of_mem h')
    have hc' := property_mul_right_of_mem_oppositeRadical hA h (inv_mem (hS c (Finset.mem_insert_self c S)))
    by_cases e : ∃ c' ∈ S, c * c'⁻¹ ∈ H
    · obtain ⟨c', h1, h2⟩ := e
      refine P_congr (fun u _ => ⟨fun ⟨d, hd, hu⟩ => ⟨d, Finset.mem_insert_of_mem hd, hu⟩, ?_⟩) ih
      rintro ⟨d, hd, hu⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact ⟨c', h1, by simpa [mul_assoc] using mul_mem hu h2⟩
      · exact ⟨d, hd, hu⟩
    · refine P_congr (fun u _ => by simp only [Finset.mem_insert, exists_eq_or_imp]) (P_union hc' ih fun u _ hu ⟨d, hd, hu'⟩ =>
        e ⟨d, hd, by simpa [mul_assoc] using mul_mem (inv_mem hu) hu'⟩)
end UnitaryLift.BlockParabolicSections
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.BlockParabolicSections
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem glDatum_torus_eq (ν : Fin n → ℤ) : (glD v (Fin n)).t ν = tG v ν :=
  Function.invFun_eq (f := (glD v (Fin n)).φ) ⟨tG v ν, rfl⟩
theorem exists_conj (a : GL (Fin n) (Fv F v)) (m : ℕ) :
    ∃ m', ∀ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m', a * u * a⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m :=
  exists_principalCongruenceSubgroupGL (((principalCongruenceSubgroupGL_open m).preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds
    (by simp [one_mem]))
variable {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ} {A : Submodule ℂ (GL (Fin n) (Fv F v) → 𝔣.Y)}
  (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A) (hAe : ∀ φ ∈ A, Eqv 𝔣 z φ)
include hA hAe
theorem P_small {M : ℕ} {w : 𝔣.Y} (hf : P A w (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) M))
    (hsc : ∀ (k : ℕ) l, 𝔣.β.HasLeviComponent l (tG v (k • mu 𝔣.β)) → ∃ c : ℂ, G4.dl 𝔣 l w = c • w)
    {p} (hp : p ∈ weightLeviGL v (mu 𝔣.β)) (m : ℕ) :
    P A w fun u => p * u * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  classical
  have hp1 : p ∈ weightParabolicGL v (mu 𝔣.β) := (Subgroup.mem_inf.1 hp).1
  obtain ⟨m', hm'⟩ := exists_conj p m
  obtain ⟨k, hk⟩ := (glD v (Fin n)).shrink (μ := mu 𝔣.β) (m := max m' 1)
    (C := (PrincipalCongruenceSubgroupGL v (Fin n) M : Set (GL (Fin n) (Fv F v))) ∩ (OppositeUnipotentRadical₂ (F := F) (v := v) 𝔣.β : Set (GL (Fin n) (Fv F v))))
    ((principalCongruenceSubgroupGL_compact M).inter_right (isClosed_unipotentRadicalGL _)) (by intro u hu; exact hu.2) (by omega)
  have hk' := hk _ (AddSubgroup.mem_top _) ((glD v (Fin n)).gap_nsmul _ k)
  rw [glDatum_torus_eq] at hk'
  set t := tG v (k • mu 𝔣.β)
  have ht : t ∈ weightLeviGL v (mu 𝔣.β) := tG_mem_levGL
  have ht1 : t ∈ weightParabolicGL v (mu 𝔣.β) := (Subgroup.mem_inf.1 ht).1
  obtain ⟨lt, hlt⟩ := exists_leviComponent_of_mem_blockParabolic (β := 𝔣.β) (Subgroup.mem_inf.1 ht).2
  obtain ⟨c, hc⟩ := hsc k lt hlt
  have h1 : P A w fun u => t⁻¹ * u * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) M := by
    have := P_smul (chi 𝔣 z lt)⁻¹ (P_conj hA hAe hf hlt ht)
    rw [inv_smul_smul₀ (chi_ne lt), hc] at this
    by_cases c0 : c = 0
    · have w0 : w = 0 := by
        have := congrArg (G4.dl 𝔣 lt⁻¹) hc
        rwa [c0, zero_smul, map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply] at this
      rw [w0]; exact P_zero
    · have := P_smul c⁻¹ this
      rwa [inv_smul_smul₀ c0] at this
  obtain ⟨m3, hm3⟩ := exists_conj t⁻¹ M
  let H : Subgroup (GL (Fin n) (Fv F v)) :=
    (PrincipalCongruenceSubgroupGL v (Fin n) M).comap (MulAut.conj t⁻¹).toMonoidHom ⊓ OppositeUnipotentRadical₂ 𝔣.β
  have hHm : ∀ u, u ∈ H ↔ t⁻¹ * u * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) M ∧ u ∈ OppositeUnipotentRadical₂ 𝔣.β := fun u => by
    rw [Subgroup.mem_inf, Subgroup.mem_comap]; simp
  have hPH : P A w (· ∈ H) := P_congr (fun u hu => by rw [hHm]; exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩) h1
  have hHE : ∀ u ∈ H, p * u * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := fun u hu => by
    obtain ⟨h2, h3⟩ := (hHm u).1 hu
    have h4 : t⁻¹ * u * t ∈ OppositeUnipotentRadical₂ 𝔣.β := by simpa using par_norm (inv_mem ht1) h3
    have h5 : t * (t⁻¹ * u * t) * t⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m' 1) := hk' _ ⟨h2, h4⟩
    rw [show t * (t⁻¹ * u * t) * t⁻¹ = u by group] at h5
    exact hm' u (principalCongruenceSubgroupGL_anti (le_max_left _ _) h5)
  have hcpt : IsCompact ((fun u => p⁻¹ * u * p) '' (PrincipalCongruenceSubgroupGL v (Fin n) m : Set (GL (Fin n) (Fv F v)))) :=
    (principalCongruenceSubgroupGL_compact m).image ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨T, -, hT⟩ := cover_cosets (principalCongruenceSubgroupGL_open m3) hcpt
  have ex : ∀ s : GL (Fin n) (Fv F v), ∃ c, c ∈ OppositeUnipotentRadical₂ 𝔣.β ∧ p * c * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧
      ((∃ c', c' ∈ OppositeUnipotentRadical₂ 𝔣.β ∧ p * c' * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ c' * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3) →
        c * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3) := fun s => by
    by_cases e : ∃ c', c' ∈ OppositeUnipotentRadical₂ 𝔣.β ∧ p * c' * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ c' * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3
    · obtain ⟨c', h1, h2, h3⟩ := e
      exact ⟨c', h1, h2, fun _ => h3⟩
    · exact ⟨1, one_mem _, by simp [one_mem], fun h => absurd h e⟩
  choose cr hc1 hc2 hc3 using ex
  refine P_congr (fun u hu => ⟨fun hx => ?_, fun hu' => ?_⟩)
    (P_cosets hA H (fun u hu => ((hHm u).1 hu).2) hPH (T.image cr) (fun d hd => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hd; exact hc1 s))
  · obtain ⟨d, hd, hu'⟩ := hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hd
    have := mul_mem (hHE _ hu') (hc2 s)
    rwa [show p * (u * (cr s)⁻¹) * p⁻¹ * (p * cr s * p⁻¹) = p * u * p⁻¹ by group] at this
  · have hi : u⁻¹ ∈ (fun u => p⁻¹ * u * p) '' (PrincipalCongruenceSubgroupGL v (Fin n) m : Set (GL (Fin n) (Fv F v))) :=
      ⟨p * u⁻¹ * p⁻¹, by simpa [mul_assoc] using inv_mem hu', by group⟩
    obtain ⟨s, hs, hs'⟩ := hT _ hi
    have hus : u * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3 := by simpa using inv_mem hs'
    have hcs := hc3 s ⟨u, hu, hu', hus⟩
    have hm : u * (cr s)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3 := by
      have := mul_mem hus (inv_mem hcs)
      rwa [show u * s * (cr s * s)⁻¹ = u * (cr s)⁻¹ by group] at this
    refine ⟨cr s, Finset.mem_image_of_mem _ hs, (hHm _).2 ⟨by simpa using hm3 _ hm, mul_mem hu (inv_mem (hc1 s))⟩⟩
end UnitaryLift.BlockParabolicSections
end
end
