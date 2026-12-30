import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem whittakerUniqueSp_holds (v : Pl F) (n : ℕ) : WhittakerUniqueSp v n := by
  rintro χ hc h1 V _ _ π ha hi ⟨ip, a, b, c⟩ l l' hl hl' h0
  obtain ⟨P, d, S, H⟩ := exists_gelfandKazhdanData_symplectic (n := n) hc h1
  exact UnitaryFormData.uniq ⟨small_symplectic, ha, a, b, c⟩ H (fun u _ => by rw [map_inv₀, ← mul_inv]; simp [Complex.mul_conj, Circle.normSq_coe])
    Measure.haar hi hl hl' h0
section tr
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def rI (v : Pl F) (e : Fin n ≃ ι) : GL (Fin n) (Fv F v) ≃* GL ι (Fv F v) :=
  Units.mapEquiv (reindexAlgEquiv (Fv F v) (Fv F v) e).toMulEquiv
theorem reindexGL_val₄ (e : Fin n ≃ ι) (g : GL (Fin n) (Fv F v)) (a b) : (rI v e g).val a b = g.val (e.symm a) (e.symm b) := rfl
theorem continuous_reindexGL₅ (e : Fin n ≃ ι) : Continuous (rI v e) := Units.continuous_iff.2
  ⟨continuous_matrix fun _ _ => gl_entry_cont _ _, continuous_matrix fun _ _ => gl_inv_entry_cont _ _⟩
theorem continuous_rI_symm (e : Fin n ≃ ι) : Continuous (rI v e).symm := Units.continuous_iff.2
  ⟨continuous_matrix fun a b => gl_entry_cont (e a) (e b), continuous_matrix fun a b => gl_inv_entry_cont (e a) (e b)⟩
variable [LinearOrder ι]
theorem rI_unitriangular_iff_uniT (e : Fin n ≃o ι) (u : GL (Fin n) (Fv F v)) :
    (∀ a b, b ≤ a → (rI v e.toEquiv u).val a b = (1 : Matrix ι ι _) a b) ↔ UniT u :=
  ⟨fun h a b l => by simpa [reindexGL_val₄, one_apply] using h (e a) (e b) (e.monotone l), fun h a b l =>
    (h (e.symm a) (e.symm b) (e.symm.monotone l)).trans (by simp [one_apply])⟩
theorem supA_rI (e : Fin n ≃o ι) (u : GL (Fin n) (Fv F v)) : supA (rI v e.toEquiv u).val = supA u.val := by
  unfold supA
  refine (Fintype.sum_equiv e.toEquiv _ _ fun i => Fintype.sum_equiv e.toEquiv _ _ fun j => ?_).symm
  simp [reindexGL_val₄]
end tr
theorem admis_comp {G H V : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup V]
    [Module ℂ V] {π : Representation ℂ H V} (e : G ≃* H) (h : Continuous e) (h' : Continuous e.symm) (ha : Admis π) :
    Admis (π.comp e.toMonoidHom) := ⟨fun x => (ha.1 x).preimage h, fun J hJ =>
  let ⟨W, a, b⟩ := ha.2 (J.comap e.symm.toMonoidHom) (hJ.preimage h')
  ⟨W, a, fun x hx => b x fun j hj => by simpa using hx _ hj⟩⟩
theorem irred_comp {G H V : Type} [Group G] [Group H] [AddCommGroup V]
    [Module ℂ V] {π : Representation ℂ H V} (e : G ≃* H) (hi : Irred π) : Irred (π.comp e.toMonoidHom) :=
  ⟨hi.1, fun W h => hi.2 W fun g x hx => by simpa using h (e.symm g) x hx⟩
theorem whittakerUniqueGL_holds (v : Pl F) : WhittakerUniqueGL v := by
  rintro ι _ _ _ χ hc h1 V _ _ π ha hi ⟨ip, a, b, c⟩ l l' hl hl' h0
  let e := monoEquivOfFin ι rfl
  obtain ⟨P, d, S, H⟩ := exists_gelfandKazhdanData_GL (n := Fintype.card ι) hc h1
  refine UnitaryFormData.uniq (π := π.comp (rI v e.toEquiv).toMonoidHom) ⟨small_GL, admis_comp _ (continuous_reindexGL₅ _) (continuous_rI_symm _) ha, a, b,
    fun g => c _⟩ H (fun u _ => by simp [Complex.mul_conj, Circle.normSq_coe]) Measure.haar (irred_comp _ hi)
    (fun u hu x => ?_) (fun u hu x => ?_) h0
  · exact (hl _ ((rI_unitriangular_iff_uniT e u).2 hu) x).trans (by rw [supA_rI])
  · exact (hl' _ ((rI_unitriangular_iff_uniT e u).2 hu) x).trans (by rw [supA_rI])
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
abbrev BorelUnipotentSp (n : ℕ) (v : Pl F) := unipotentRadicalSp (wtB n) (Fv F v)
def kS (χ : AddChar (Fv F v) Circle) (g : Sp n (Fv F v)) : ℂ := (χ (genericCharacterArg 2⁻¹ g) : ℂ)⁻¹
theorem weyl_fixed_or_not_relevant_symplectic (h1 : χ ≠ 1) {r : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)} (hr : ∀ a, Sg r a (π a)) :
    cη r⁻¹ = r ∨ ∃ a ∈ BorelUnipotentSp n v, ∃ b ∈ BorelUnipotentSp n v, a * r = r * b ∧ kS χ a ≠ kS χ b := by
  unfold kS
  obtain ⟨ε, hε⟩ : ∃ ε : SymplecticIndex₂ n → Fv F v, ∀ a, r.val a (π a) = ε a := ⟨_, fun _ => rfl⟩
  have e0 : ∀ a, ε a ≠ 0 := fun a => hε a ▸ (hr a).ne
  have sw : ∀ a, π a.swap = (π a).swap := fun a => not_not.1 fun k => by
    have := (hr a).one
    rw [symplectic_inv_apply, hr _ _ (Ne.symm k)] at this; simp at this
  have sy : ∀ a, ε a * (sg _ (π a) * sg _ a * ε a.swap) = 1 := fun a => by
    have := (hr a).one
    rwa [symplectic_inv_apply, ← sw, hε, hε] at this
  have cj : ∀ (x : Sp n (Fv F v)) i j, (r * x * r⁻¹).val i j = ε i * x.val (π i) (π j) * (ε j)⁻¹ := fun x i j => by
    have := congrFun (congrFun (congrArg Subtype.val (inv_mul_cancel_right (r * x) r)) i) (π j)
    rw [(hr i).row, mul_val, mul_apply, Finset.sum_eq_single j
      (fun c _ z => by rw [hr c _ (π.injective.ne z.symm), mul_zero]) (by simp), hε, hε] at this
    rw [← this, mul_inv_cancel_right₀ (e0 j)]
  rw [or_iff_not_imp_right]
  intro H
  have := mirror (π := (ρ n).symm.trans (π.trans (ρ n)))
      (e := fun x => ε ((ρ n).symm x) * dd v n ((ρ n).symm x) * dd v n (π ((ρ n).symm x))) fun a b e l => by
    obtain ⟨a, rfl⟩ := (ρ n).surjective a
    obtain ⟨b, rfl⟩ := (ρ n).surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at l ⊢
    have ab : ρ n a < ρ n b := by show (ρ n a : ℕ) < ρ n b; omega
    have n1 : a ≠ b := fun z => ab.ne (by rw [z])
    have n2 := π.injective.ne n1
    have := char_sep h1 (x := dd v n a * dd v n b * (ε a * (ε b)⁻¹))
        (y := if (ρ n (π b) : ℕ) = ρ n (π a) + 1 then dd v n (π a) * dd v n (π b) else 0) fun c => by
      have q : r * rtE n2 c * r⁻¹ = rtE n1 (ε a * (ε b)⁻¹ * c) := Subtype.ext (Matrix.ext fun i j => by
        rw [cj, rootElement_val₂, rootElement_val₂, mul_add, mul_add, add_mul, add_mul]
        simp only [← sw, EmbeddingLike.apply_eq_iff_eq]
        congr 1
        · congr 1
          · by_cases z : i = j
            · subst z; rw [one_apply_eq, one_apply_eq, mul_one, mul_inv_cancel₀ (e0 i)]
            · simp [one_apply_ne z, one_apply_ne (π.injective.ne z)]
          · split_ifs with y
            · rw [y.1, y.2]; ring
            · simp
        · split_ifs with y
          · have := sy a; have := sy b; have := e0 b; have := e0 a.swap
            have := symplecticSign_mul_self₂ (v := v) a; have := symplecticSign_mul_self₂ (v := v) b
            have := symplecticSign_mul_self₂ (v := v) (π a); have := symplecticSign_mul_self₂ (v := v) (π b)
            rw [y.1, y.2]; field_simp; grind
          · simp)
      by_contra z
      refine H ⟨_, rootElement_mem_unipotentRadicalSp n1 (ρ_lt.1 ab) (ε a * (ε b)⁻¹ * c), _, rootElement_mem_unipotentRadicalSp n2 (ρ_lt.1 l) c, by rw [← q]; simp, ?_⟩
      simpa only [genericArgument_rootElement n1 ab, genericArgument_rootElement n2 l, if_pos e, mul_assoc, ne_eq, _root_.inv_inj, Circle.coe_inj] using z
    have d0 : ∀ a, dd v n a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (diagonalSign_mul_self a)
    split_ifs at this with y
    · refine ⟨y, ?_⟩
      have := e0 b; have := diagonalSign_mul_self (v := v) b; have := diagonalSign_mul_self (v := v) (π a)
      field_simp at *; grind
    · simp [e0, d0] at this
  replace this : ∀ a, π (π a) = a ∧ ε (π a).swap * dd v n (π a).swap * dd v n a.swap =
      ε a * dd v n a * dd v n (π a) := fun a => by
    have := this (ρ n a)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, ← ρ_swap, EmbeddingLike.apply_eq_iff_eq, sw] at this
    have e : π (π a) = a := by simpa using congrArg Sum.swap this.1
    exact ⟨e, by simpa only [e] using this.2⟩
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [cη_val, symplectic_inv_apply]
  by_cases e : b = π a
  · have e1 := hε (π a).swap
    rw [sw, (this a).1] at e1
    have := (this a).2; have := symplecticSign_mul_self₂ (v := v) a; have := symplecticSign_mul_self₂ (v := v) (π a)
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) (π a)
    rw [e, e1, hε, et, et]; grind
  · rw [hr a b e, hr b.swap a.swap fun z => e ?_]
    · simp
    · rw [sw] at z
      rw [show a = π b by simpa using congrArg Sum.swap z, (this b).1]
theorem monomial_conj_val {r : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)} (hr : ∀ a, Sg r a (π a)) (x : Sp n (Fv F v)) (i j) :
    (r * x * r⁻¹).val i j = r.val i (π i) * x.val (π i) (π j) * (r.val j (π j))⁻¹ := by
  have := congrFun (congrFun (congrArg Subtype.val (inv_mul_cancel_right (r * x) r)) i) (π j)
  rw [(hr i).row, mul_val, mul_apply, Finset.sum_eq_single j
    (fun c _ z => by rw [hr c _ (π.injective.ne z.symm), mul_zero]) (by simp)] at this
  rw [← this, mul_inv_cancel_right₀ (hr j).ne]
theorem mon_ne {r : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)} (hr : ∀ a, Sg r a (π a)) (x : Sp n (Fv F v)) (i j) :
    (r * x * r⁻¹).val i j = 0 ↔ x.val (π i) (π j) = 0 := by simp [monomial_conj_val hr, (hr _).ne]
theorem mon_one {r : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)} (hr : ∀ a, Sg r a (π a)) {x : Sp n (Fv F v)} {i j}
    (h : x.val (π i) (π j) = (1 : Matrix _ _ (Fv F v)) (π i) (π j)) :
    (r * x * r⁻¹).val i j = (1 : Matrix _ _ (Fv F v)) i j := by
  rw [monomial_conj_val hr, h]
  by_cases e : i = j
  · subst e; simp [(hr _).ne]
  · simp [one_apply_ne e, one_apply_ne (π.injective.ne e)]
theorem J_val (a b : SymplecticIndex₂ n) : Matrix.J (Fin n) (Fv F v) a b = if b = a.swap then -sg _ a else 0 := by
  rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.J, one_apply, eq_comm, sg]
  split_ifs <;> simp
theorem exists_mon (ω : Equiv.Perm (SymplecticIndex₂ n)) (hω : ∀ a, ω a.swap = (ω a).swap) (ε : SymplecticIndex₂ n → Fv F v)
    (hε : ∀ a, ε a * sg _ (ω a) * ε a.swap = sg _ a) :
    ∃ r : Sp n (Fv F v), ∀ a, Sg r a (ω a) ∧ r.val a (ω a) = ε a := by
  refine ⟨⟨of fun a b => if b = ω a then ε a else 0, ?_⟩, fun a => ⟨fun b e => if_neg e, if_pos rfl⟩⟩
  rw [SymplecticGroup.mem_iff]
  refine Matrix.ext fun a c => ?_
  simp only [mul_apply, of_apply, transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [J_val, ← hω, EmbeddingLike.apply_eq_iff_eq]
  split_ifs with e
  · rw [e, ← hε a]; ring
  · simp
theorem strict_id {m : ℕ} {f : Fin m → Fin m} (h : StrictMono f) (x) : f x = x := le_antisymm h.apply_le h.le_apply
theorem exists_sorting_perm_comm_swap (g : SymplecticIndex₂ n → ℤ) (hg : ∀ a, g a.swap = -g a) : ∃ ω : Equiv.Perm (SymplecticIndex₂ n),
    (∀ a b, ρ n (ω a) < ρ n (ω b) ↔ g a < g b ∨ g a = g b ∧ ρ n a < ρ n b) ∧ ∀ a, ω a.swap = (ω a).swap := by
  let k : Fin (n + n) → ℤ ×ₗ Fin (n + n) := fun x => toLex (g ((ρ n).symm x), x)
  have s : StrictMono (k ∘ Tuple.sort k) := (Tuple.monotone_sort _).strictMono_of_injective
    ((show Function.Injective k from fun a b e => congrArg (fun x => (ofLex x).2) e).comp (Equiv.injective _))
  let ω := (ρ n).trans ((Tuple.sort k).symm.trans (ρ n).symm)
  have h : ∀ a b, ρ n (ω a) < ρ n (ω b) ↔ g a < g b ∨ g a = g b ∧ ρ n a < ρ n b := fun a b => by
    rw [← s.lt_iff_lt]; simp [ω, k, Prod.Lex.toLex_lt_toLex]
  refine ⟨ω, h, fun a => ?_⟩
  have := strict_id (f := fun x => (ρ n (ω (ω.symm ((ρ n).symm x)).swap)).rev) (fun x y l => by
    obtain ⟨a, rfl⟩ := (ω.trans (ρ n)).surjective x
    obtain ⟨b, rfl⟩ := (ω.trans (ρ n)).surjective y
    simpa [h, hg, ρ_swap, eq_comm] using l) (ρ n (ω a))
  apply (ρ n).injective
  rw [ρ_swap, ← this]; simp
def cons (a b : SymplecticIndex₂ n) : Prop := (ρ n b : ℕ) = ρ n a + 1
instance (a b : SymplecticIndex₂ n) : Decidable (cons a b) := inferInstanceAs (Decidable (_ = _))
theorem cons_iff {a b : SymplecticIndex₂ n} : cons a b ↔ ρ n a < ρ n b ∧ ∀ c, ρ n a < ρ n c → ¬ ρ n c < ρ n b :=
  ⟨fun h => ⟨by rw [Fin.lt_def, h]; omega, fun c x y => by rw [Fin.lt_def] at x y; rw [h] at y; omega⟩, fun h => by
    have l : (ρ n a : ℕ) < ρ n b := h.1
    have := h.2 ((ρ n).symm ⟨ρ n a + 1, by omega⟩)
    simp only [Equiv.apply_symm_apply, Fin.lt_def] at this
    unfold cons; omega⟩
theorem two_mul_genericArgument {x : Sp n (Fv F v)} (hx : x ∈ BorelUnipotentSp n v) :
    2 * genericCharacterArg 2⁻¹ x = ∑ a, ∑ b, if cons a b then dd v n a * dd v n b * x.val a b else 0 := by
  have e := genericCharacterArg_inv 0 hx
  simp only [genericArgument_eq_sum, mul_zero, add_zero, symplectic_inv_apply, sg, Sum.elim_inl, one_mul, Sum.swap_inl] at e
  simp only [genericArgument_eq_sum, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [show (∑ a : Fin n, ∑ b : Fin n, if cons (.inr a) (.inl b) then dd v n (.inr a) * dd v n (.inl b) *
    x.val (.inr a) (.inl b) else 0) = 0 from Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      if_neg (by have := a.2; have := b.2; simp only [cons, ρ_l, ρ_r]; omega),
    show (∑ a : Fin n, ∑ b : Fin n, if cons (.inr a) (.inr b) then dd v n (.inr a) * dd v n (.inr b) *
      x.val (.inr a) (.inr b) else 0) = -∑ b : Fin n, ∑ a : Fin n, if (a : ℕ) = b + 1 then
        x.val (.inr a) (.inr b) else 0 by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have := a.2; have := b.2
      by_cases c : (a : ℕ) = b + 1
      · rw [if_pos c, if_pos (by simp only [cons, ρ_r]; omega)]
        simp [GelfandKazhdan.dd, c, ← add_assoc, pow_succ, ← mul_pow]
      · rw [if_neg c, if_neg (by simp only [cons, ρ_r]; omega), neg_zero], e,
    show (∑ a : Fin n, ∑ b : Fin n, if cons (.inl a) (.inr b) then dd v n (.inl a) * dd v n (.inr b) *
      x.val (.inl a) (.inr b) else 0) = ∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then x.val (.inl i) (.inr j) else 0 from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        have := a.2; have := b.2
        by_cases c : (a : ℕ) + 1 = n ∧ (b : ℕ) + 1 = n
        · rw [if_pos c, if_pos (by simp only [cons, ρ_r, ρ_l]; omega),
            show dd v n (.inr b) = 1 from Even.neg_one_pow ⟨n, by omega⟩]; simp [GelfandKazhdan.dd]
        · rw [if_neg c, if_neg (by simp only [cons, ρ_r, ρ_l]; omega)]]
  simp only [cons, ρ_l, GelfandKazhdan.dd, Sum.elim_inl, one_mul]
  field_simp; ring
theorem et_cons {a b : SymplecticIndex₂ n} (h : cons a b) : et v b = -et v a := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;> simp only [cons, ρ_l, ρ_r] at h
  · simp [et, GelfandKazhdan.dd, sg, h, ← add_assoc, pow_succ]
  · rw [show b = a from Fin.ext (by omega)]; simp [et, GelfandKazhdan.dd, sg]
  · omega
  · simp [et, GelfandKazhdan.dd, sg, show (a : ℕ) = b + 1 by omega, ← add_assoc, pow_succ]
theorem mem_borelUnipotentSp {x : Sp n (Fv F v)} : x ∈ BorelUnipotentSp n v ↔ ∀ a b, ρ n b ≤ ρ n a → x.val a b = (1 : Matrix _ _ (Fv F v)) a b := by
  simp only [mem_unipotentRadicalSp, Rad, ← not_lt, ρ_lt]
theorem rank_le_of_mem_borelUnipotentSp {x : Sp n (Fv F v)} (h : x ∈ BorelUnipotentSp n v) {a b} (e : x.val a b ≠ 0) : ρ n a ≤ ρ n b := not_lt.1 fun l =>
  e ((mem_borelUnipotentSp.1 h a b l.le).trans (one_apply_ne (by rintro rfl; simp at l)))
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
