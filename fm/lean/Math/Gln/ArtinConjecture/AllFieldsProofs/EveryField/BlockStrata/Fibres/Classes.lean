import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.CubesAndLattices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ArtinAllFields.Kron.EulerLocalisation
open Filter Topology
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
open ArtinAllFields ArtinAllFields.Ch ArtinAllFields.Cx

variable {R Δ I Q W₀ M : Type} [CommRing R] [CommGroup Δ] [MulAction Δ I] [AddCommGroup Q] [TopologicalSpace Q]
  [NonarchimedeanAddGroup Q] [T2Space Q] [AddCommGroup W₀] [Module R W₀] [AddCommGroup M] [Module R M]
  {Λ : AddSubgroup Q} {τ : Δ → Q}

def tau (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ') : Additive Δ →+ Q := .mk' (fun t => τ t.toMul) fun _ _ => mul _ _

def gn (s : List I) : fibSub R Λ W₀ →ₗ[R] (fib R I Λ τ W₀).Ch := ((fib R I Λ τ W₀).isCo_of.lin s).lm

def cls (q : (fib R I Λ τ W₀).Ch →ₗ[R] M) (U : CompactOpenOverlattice Λ) (ξ : Q ⧸ U.1) : List I → W₀ →ₗ[R] M :=
  fun s => q ∘ₗ gn s ∘ₗ bx U ξ

theorem cls_apply (q : (fib R I Λ τ W₀).Ch →ₗ[R] M) (U : CompactOpenOverlattice Λ) (ξ : Q ⧸ U.1) (s : List I) (w : W₀) :
    cls q U ξ s w = q ((fib R I Λ τ W₀).of s (bx (R := R) U ξ w).1) := rfl

variable (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1) (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ')
  (q : (fib R I Λ τ W₀).Ch →ₗ[R] M) (hq : ∀ x, q (d x) = 0)

theorem cls_nil (U : CompactOpenOverlattice Λ) (ξ) : cls q U ξ [] = 0 := LinearMap.ext fun w => by simp [cls_apply]

include free mul in
theorem cls_eqv (U : CompactOpenOverlattice Λ) (ξ : Q ⧸ U.1) (t : Additive Δ) :
    Kron.EulerLocalisation.T t (cls q U ((tau mul t : Q ⧸ U.1) + ξ)) = cls q U ξ := by
  refine funext fun s => LinearMap.ext fun w => ?_
  have v := valid (R := R) (W₀ := W₀) (Λ := Λ) free mul
  have e : (bx (R := R) U ((tau mul t : Q ⧸ U.1) + ξ) w).1 = (fib R I Λ τ W₀).ρ t.toMul (bx (R := R) U ξ w).1 := by
    funext x
    show _ = (bx (R := R) U ξ w).1 (x - τ t.toMul)
    simp only [overlatticeCosetFunction_apply]
    exact if_congr (by rw [QuotientAddGroup.mk_sub, sub_eq_iff_eq_add']; rfl) rfl rfl
  rw [Kron.EulerLocalisation.T_apply, cls_apply, cls_apply, e]
  exact congrArg q (v.of_act t.toMul (bx (R := R) U ξ w).2)

include free mul hq in
theorem cls_closed (U : CompactOpenOverlattice Λ) (ξ) : Kron.EulerLocalisation.D (cls q U ξ) = 0 := by
  refine funext fun s => LinearMap.ext fun w => ?_
  have v := valid (R := R) (W₀ := W₀) (Λ := Λ) free mul
  rw [Kron.EulerLocalisation.D_apply]
  refine (ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ (R := R) w) (cls q U ξ) s).trans ?_
  refine ((ArtinSoluble.Z.K.map_cob q (fun t => (fib R I Λ τ W₀).of t (bx (R := R) U ξ w).1) s).symm.trans ?_)
  rw [← v.d_of (bx (R := R) U ξ w).2, hq]
  rfl

include free mul hq in
theorem cls_mem (U : CompactOpenOverlattice Λ) (ξ) : cls q U ξ ∈ Kron.EulerLocalisation.Z I (W₀ →ₗ[R] M) (U.1.comap (tau mul)) :=
  ⟨cls_closed free mul q hq U ξ, fun l hl => by
    conv_lhs => rw [← zero_add ξ, ← (QuotientAddGroup.eq_zero_iff (tau mul l)).2 hl]
    exact cls_eqv free mul q U ξ l⟩

variable (de : DenseRange τ)

include free mul hq de in
theorem ω_cls (U : CompactOpenOverlattice Λ) (ξ) (i j : I) {ts : List (Additive Δ)} (h : ∀ t ∈ ts, tau mul t ∈ U.1) :
    Kron.EulerLocalisation.ω i ts (cls q U ξ) = Kron.EulerLocalisation.ω j ts (cls q U 0) := by
  have := QuotientAddGroup.discreteTopology U.2.1
  obtain ⟨γ, hγ⟩ : ∃ γ, (τ γ : Q ⧸ U.1) = ξ := de.exists_mem_open
    ((isOpen_discrete {ξ}).preimage QuotientAddGroup.continuous_mk) ⟨ξ.out, Quotient.out_eq ξ⟩
  have e : Kron.EulerLocalisation.T (Additive.ofMul γ) (cls q U ξ) = cls q U 0 := by
    conv_lhs => rw [← add_zero ξ, ← hγ]
    exact cls_eqv free mul q U 0 _
  rw [← e, Kron.EulerLocalisation.ω_T j (cls_mem free mul q hq U ξ) h, Kron.EulerLocalisation.ω_base i (cls_mem free mul q hq U ξ) h j]

variable (R W₀ I Λ τ) in
abbrev Cls : Type := (fib R I Λ τ W₀).Ch ⧸ LinearMap.range (fib R I Λ τ W₀).D

variable (R W₀ Λ τ) in
def om (i : I) (U : CompactOpenOverlattice Λ) (ts : List (Additive Δ)) : W₀ →ₗ[R] Cls R I W₀ Λ τ :=
  Kron.EulerLocalisation.ω i ts (cls (LinearMap.range (fib R I Λ τ W₀).D).mkQ U 0)

theorem mkQ_d (x : (fib R I Λ τ W₀).Ch) : (LinearMap.range (fib R I Λ τ W₀).D).mkQ (d x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

variable (R W₀) in
def EdgeGeneratedClassGroup (i : I) (U : CompactOpenOverlattice Λ) (S : Set (Additive Δ)) : AddSubgroup (W₀ →ₗ[R] Cls R I W₀ Λ τ) :=
  .closure {φ | ∃ ts, (∀ t ∈ ts, t ∈ S) ∧ om R W₀ Λ τ i U ts = φ}

theorem VU_mono_of_subset (i : I) (U : CompactOpenOverlattice Λ) {S S' : Set (Additive Δ)} (h : S ⊆ S') : EdgeGeneratedClassGroup R W₀ (τ := τ) i U S ≤ EdgeGeneratedClassGroup R W₀ i U S' :=
  AddSubgroup.closure_mono fun _ ⟨ts, m, e⟩ => ⟨ts, fun t k => h (m t k), e⟩

theorem finite_of_mem_VU (i : I) (U : CompactOpenOverlattice Λ) {S : Set (Additive Δ)} {φ} (h : φ ∈ EdgeGeneratedClassGroup R W₀ (τ := τ) i U S) :
    ∃ s : Finset (Additive Δ), ↑s ⊆ S ∧ φ ∈ EdgeGeneratedClassGroup R W₀ i U s := by
  induction h using AddSubgroup.closure_induction with
  | mem x m =>
    obtain ⟨ts, m, rfl⟩ := m
    exact ⟨ts.toFinset, fun t k => m t (by simpa using k), AddSubgroup.subset_closure ⟨ts, fun t k => by simpa using k, rfl⟩⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨s, s1, s2⟩ := a
    obtain ⟨s', t1, t2⟩ := b
    exact ⟨s ∪ s', by simp [s1, t1], add_mem (VU_mono_of_subset i U (by simp) s2) (VU_mono_of_subset i U (by simp) t2)⟩
  | neg x _ a => exact a.imp fun _ h => ⟨h.1, neg_mem h.2⟩

variable (R W₀ Λ τ) in
def AllLatticeClasses (i : I) : Set (W₀ →ₗ[R] Cls R I W₀ Λ τ) := {φ | ∃ U : CompactOpenOverlattice Λ, φ ∈ EdgeGeneratedClassGroup R W₀ i U {t | τ t.toMul ∈ U.1}}

variable (tf : ∀ γ : Δ, IsOfFinOrder γ → γ = 1)

include free mul de tf in
theorem VU_antitone_of_le (i : I) {U U' : CompactOpenOverlattice Λ} (le : U'.1 ≤ U.1) :
    EdgeGeneratedClassGroup R W₀ i U {t | τ t.toMul ∈ U.1} ≤ EdgeGeneratedClassGroup R W₀ (τ := τ) i U' {t | τ t.toMul ∈ U'.1} := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨ts, m, rfl⟩
  set H := EdgeGeneratedClassGroup R W₀ (τ := τ) i U' {t | τ t.toMul ∈ U'.1}
  set k := (LinearMap.range (fib R I Λ τ W₀).D).mkQ
  have hk : ∀ x, k (d x) = 0 := mkQ_d
  let f := QuotientAddGroup.mk' H
  obtain ⟨fr, hfr⟩ := (valid (R := R) (W₀ := W₀) (Λ := Λ) free mul).exists_coord
  obtain ⟨b, hb⟩ := ArtinAllFields.Cx.Tori.exact_of_tori (v := i) (fr := Additive.ofMul ∘ fr)
    (fun t v => congrArg Additive.ofMul (hfr t.toMul v))
    (fun t ht => ⟨1, by rw [one_nsmul]; exact congrArg Additive.ofMul (tf t.toMul ht), fun b => one_nsmul b⟩)
    ((QuotientAddGroup.mk' U'.1).comp (tau mul)) (fun ξ s => f (cls k U' ξ s))
    (fun ξ => by simp [cls_nil])
    (fun ξ => funext fun s => by
      rw [Kron.EulerLocalisation.D_apply]
      refine (ArtinSoluble.Z.K.map_cob f (cls k U' ξ) s).symm.trans ?_
      rw [← Kron.EulerLocalisation.D_apply, cls_closed free mul k hk U' ξ]; exact map_zero f)
    (fun t ξ => funext fun s => congrArg f (congrFun (cls_eqv free mul k U' ξ t) s))
    (fun ξ us mu => by
      have mu' : ∀ t ∈ us, tau mul t ∈ U'.1 := fun t h => (QuotientAddGroup.eq_zero_iff _).1 (mu t h)
      rw [← map_ω, ω_cls free mul k hk de U' ξ i i mu']
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨us, mu', rfl⟩)) ts.toFinset
  have := QuotientAddGroup.discreteTopology U'.2.1
  have fin : ((QuotientAddGroup.mk : Q → Q ⧸ U'.1) '' U.1).Finite :=
    (U.2.2.1.image QuotientAddGroup.continuous_mk).finite_of_discrete
  have memF (x : Q) : (x : Q ⧸ U'.1) ∈ fin.toFinset ↔ x ∈ U.1 := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun ⟨y, my, e⟩ => by simpa using add_mem my (le (QuotientAddGroup.eq.1 e)), fun h => ⟨x, h, rfl⟩⟩
  have spl (s : List I) : cls k U 0 s = ∑ ξ ∈ fin.toFinset, cls k U' ξ s := by
    refine LinearMap.ext fun w => ?_
    simp only [cls, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum, ← map_sum]
    congr 2
    refine Subtype.ext (funext fun x => ?_)
    simp only [Submodule.coe_sum, Finset.sum_apply, overlatticeCosetFunction_apply, Finset.sum_ite_eq]
    exact if_congr ((QuotientAddGroup.eq_zero_iff x).trans (memF x).symm) rfl rfl
  let β : List I → _ := fun s => ∑ ξ ∈ fin.toFinset, b ξ s
  have per : ArtinAllFields.Cx.Tori.Per {t | t ∈ ts} β := by
    refine ⟨Finset.sum_eq_zero fun ξ _ => (hb ξ).1, fun t mt => funext fun s => ?_⟩
    show ∑ ξ ∈ fin.toFinset, b ξ (s.map (t +ᵥ ·)) = ∑ ξ ∈ fin.toFinset, b ξ s
    have e (ξ : Q ⧸ U'.1) : b ((tau mul t : Q ⧸ U'.1) + ξ) (s.map (t +ᵥ ·)) = b ξ s :=
      congrFun ((hb ξ).2.2 t (by simpa using mt)) s
    refine (Finset.sum_equiv (Equiv.addLeft (tau mul t : Q ⧸ U'.1)) (fun ξ => ?_) fun ξ _ => (e ξ).symm).symm
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    simp only [Equiv.coe_addLeft, ← QuotientAddGroup.mk_add, memF]
    exact (U.1.add_mem_cancel_left (m t mt)).symm
  have db : Kron.EulerLocalisation.D β = fun s => f (cls k U 0 s) := by
    have : β = ∑ ξ ∈ fin.toFinset, b ξ := funext fun s => (Finset.sum_apply s _ _).symm
    rw [this, map_sum]
    funext s
    rw [Finset.sum_apply, spl, map_sum]
    exact Finset.sum_congr rfl fun ξ _ => congrFun (hb ξ).2.1 s
  have := per.ω_D i (ts := ts) fun t h => h
  rw [db, ← map_ω] at this
  exact (QuotientAddGroup.eq_zero_iff _).1 this

variable {p g₀ : ℕ} [Fact p.Prime]
  (rk : ∀ s : Finset Δ, ∃ e : Fin g₀ → Δ, Subgroup.closure (s : Set Δ) = Subgroup.closure (Set.range e)) (hp : ∀ w : W₀, p • w = 0)

include free mul de tf rk hp in
theorem card_latticeClasses_le [LocallyCompactSpace Q] (cpt : IsCompact (Λ : Set Q)) (i : I) (F : Finset (W₀ →ₗ[R] Cls R I W₀ Λ τ))
    (hF : ↑F ⊆ AllLatticeClasses R W₀ Λ τ i) : F.card ≤ p ^ nodupWordCount g₀ := by
  obtain ⟨U, hU⟩ : ∃ U : CompactOpenOverlattice Λ, ∀ φ ∈ F, φ ∈ EdgeGeneratedClassGroup R W₀ i U {t | τ t.toMul ∈ U.1} := by
    induction F using Finset.induction with
    | empty => exact ⟨(exists_flat cpt (P := ⊤) (by simp) le_top).choose, by simp⟩
    | insert φ F _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hF
      obtain ⟨U, hU⟩ := ih hF.2
      obtain ⟨U', hU'⟩ := hF.1
      refine ⟨U.inf U', Finset.forall_mem_insert _ _ _ |>.2 ⟨VU_antitone_of_le free mul de tf i ?_ hU', fun ψ h => VU_antitone_of_le free mul de tf i ?_ (hU ψ h)⟩⟩
      · exact (inf_le_right : U.1 ⊓ U'.1 ≤ U'.1)
      · exact (inf_le_left : U.1 ⊓ U'.1 ≤ U.1)
  choose s s1 s2 using fun φ : F => finite_of_mem_VU i U (hU φ.1 φ.2)
  obtain ⟨e, he⟩ := rk ((Finset.univ.biUnion s).image Additive.toMul)
  let L := U.1.comap (tau mul)
  have le1 : AddSubgroup.closure (Additive.ofMul '' ((Finset.univ.biUnion s).image Additive.toMul : Set Δ)) ≤ L :=
    (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨_, h, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion] at h
      obtain ⟨t, ⟨φ, -, mt⟩, rfl⟩ := h
      exact s1 φ mt)
  have eL (j : Fin g₀) : Additive.ofMul (e j) ∈ L :=
    le1 (ofMul_mem_closure (he ▸ Subgroup.subset_closure ⟨j, rfl⟩))
  have := Fintype.ofFinite {l : List (Fin g₀) // l.Nodup}
  have pB : ∀ φ : W₀ →ₗ[R] Cls R I W₀ Λ τ, p • φ = 0 := fun φ =>
    LinearMap.ext fun w => by rw [LinearMap.smul_apply, ← map_nsmul, hp, map_zero]; rfl
  rw [nodupWordCount, Nat.card_eq_fintype_card]
  refine card_le_closure pB (fun l : {l : List (Fin g₀) // l.Nodup} => om R W₀ Λ τ i U (l.1.map (Additive.ofMul ∘ e))) F fun φ mφ => ?_
  refine (AddSubgroup.closure_le _).2 ?_ (s2 ⟨φ, mφ⟩)
  rintro _ ⟨ts, m, rfl⟩
  refine ω_mem_of_edges (L := L) (Additive.ofMul ∘ e) eL i (cls_mem free mul _ mkQ_d U 0) (fun ws => ?_) fun t ht => ?_
  · by_cases nd : ws.Nodup
    · exact AddSubgroup.subset_closure ⟨⟨ws, nd⟩, rfl⟩
    · rw [ArtinAllFields.Cx.Tori.ω_not_nodup]
      · exact zero_mem _
      · exact fun h => nd (List.Nodup.of_map _ h)
  · have : t.toMul ∈ Subgroup.closure (Set.range e) := he ▸ Subgroup.subset_closure
      (Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_biUnion.2 ⟨⟨φ, mφ⟩, Finset.mem_univ _, m t ht⟩, rfl⟩))
    simpa [Set.range_comp] using ofMul_mem_closure this

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FibreCubesAndLattices
