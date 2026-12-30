import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Pointwise
open Function Filter Topology Set
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FibA
open ArtinAllFields.Ch ArtinAllFields.Ch.Sys ArtinAllFields.Ch.DifferentialGrading ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Ind

section surj
variable {R Γ I A B : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {Φ : Sys R Γ I A} {Ψ : Sys R Γ I B} {f : A → B}

theorem surj (m : Φ.IsMap Ψ id id f) (h : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) : Surjective (Φ.map Ψ id f) := by
  intro x
  refine LinearMap.mem_range.1 (Sys.Ch.ind (fun s b hb => ?_) (fun _ _ => add_mem) x)
  by_cases n : s = []
  · simp [n]
  obtain ⟨a, ha, rfl⟩ := h s n b hb
  exact ⟨_, (m.map_of ha).trans (by rw [List.map_id])⟩

end surj

variable {R G Q Γ I M : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {H : Subgroup G} [IsClosed (H : Set G)] {χ : H →* Rˣ} [AddCommGroup M] [Module R M]
  {f : G → M} {U : ℕ → Subgroup G} {Z₀ Z C W : Set (G ⧸ H)}

theorem exists_supp (i : IsInd χ f) : ∃ C : Set (G ⧸ H), IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨C, c, h⟩ := i.cpt
  refine ⟨_, (c.inter_right (i.lc.isOpen_fiber 0).isClosed_compl).image QuotientGroup.continuous_mk, fun a => ⟨fun ⟨b, m, e⟩ z => m.2 ?_, fun n => ?_⟩⟩
  · simpa [z] using i.eqv a ⟨_, QuotientGroup.eq.1 e.symm⟩
  · obtain ⟨h, m⟩ := h a n
    exact ⟨_, ⟨m, fun z => n (by simpa [i.eqv] using congrArg ((χ h)⁻¹ • ·) (show f (a * h) = 0 from z))⟩, by simp⟩

theorem ind_cut (e : ∀ a (h : H), f (a * h) = χ h • f a) (lc : IsLocallyConstant f) (c : IsCompact W) (o : IsOpen W) :
    IsInd χ (cosetTruncation (R := R) W f) := by
  obtain ⟨D, d, le⟩ := exists_over (fun y => nhdsWithin_le_nhds.trans (QuotientGroup.isOpenMap_coe.nhds_le y)) c fun x _ => QuotientGroup.mk_surjective x
  refine ⟨by simp [e], ?_, D, d, fun a n => ?_⟩
  · rw [funext (cosetTruncation_apply W f)]; exact (LocallyConstant.indicator ⟨f, lc⟩ (IsClopen.preimage ⟨c.isClosed, o⟩ QuotientGroup.continuous_mk)).2
  · obtain ⟨b, m, e⟩ := le (show ↑a ∈ W from by_contra fun h => n (by simp [h]))
    exact ⟨⟨_, QuotientGroup.eq.1 e.symm⟩, by simpa⟩

variable {𝒮 : Submodule R (G → M)} [Group Γ] [MulAction Γ I] {ι : Γ →* G} (F : FrameW χ U Z₀ Z 𝒮)
include F

theorem eqv (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) (a) (h : H) : f (a * h) = χ h • f a := by obtain ⟨g, m, rfl⟩ := m; simp [((F.mem g).1 m.1).eqv]

theorem supp (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) : ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨g, m, rfl⟩ := m
  obtain ⟨C, c, h⟩ := exists_supp ((F.mem g).1 m.1)
  exact ⟨Z ∩ C, QuotientGroup.forall_mk.2 fun a k => ⟨k.1, fun z => (h a).1 k.2 (m.2 a z)⟩, c.inter_left F.cl, by simp [h]⟩

theorem valid (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (s₀ : Stable Z₀ ι) (s : Stable Z ι) : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Valid := by
  refine ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [csW], by simp [csW, mul_assoc], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, ?_, fun _ _ f (m : f = 0) => m ▸ rfl⟩
  rintro γ _ _ ⟨g, m, rfl⟩
  obtain ⟨e, lc, C, c, h⟩ := (F.mem g).1 m.1
  exact ⟨fun a => g ((ι γ)⁻¹ * a), ⟨(F.mem _).2 ⟨by simp only [← mul_assoc, e, implies_true], lc.comp_continuous (continuous_const_mul _), _,
    c.image (continuous_const_mul (ι γ)), fun a n => (h _ n).imp fun _ m => ⟨_, m, by simp [mul_assoc]⟩⟩, fun a k => m.2 _ ((s₀ γ a).2 k)⟩,
    funext fun a => by simp only [csW, cosetTruncation_apply, s γ a]⟩

variable {ρ : G ⧸ H → G ⧸ H}

theorem cut_mem (cρ : ContinuousOn ρ (Z \ Z₀)) (w : IsClopen W) (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) : cosetTruncation (R := R) (ρ ⁻¹' W) f ∈ vanishingSectionsValued R Z₀ Z 𝒮 := by
  obtain ⟨C, le, c, h⟩ := supp F m
  obtain ⟨g, m, rfl⟩ := m
  have cl {W} := (cρ.mono le).preimage_isClosed_of_isClosed (t := W) c.isClosed
  obtain ⟨V, c, o, l, k⟩ := exists_between F.tower (c.of_isClosed_subset (cl w.1) inter_subset_left) (cl w.compl.1).isOpen_compl fun _ a b => b.2 a.2
  have i := (F.mem g).1 m.1
  refine ⟨_, ⟨(F.mem _).2 (ind_cut i.eqv i.lc c o), fun a z => by simp [show g a = 0 from m.2 a z]⟩, funext fun a => ?_⟩
  have := And.intro (h a) (And.intro (@l a) (@k a))
  simp only [cosetTruncation_apply, mem_preimage, mem_inter_iff, mem_compl_iff] at this ⊢
  clear * - this; grind

theorem bounds (v : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Valid) (cρ : ContinuousOn ρ (Z \ Z₀)) (inv : ∀ γ (a : G), ↑a ∈ Z \ Z₀ → ρ ↑(ι γ * a) = ρ a)
    (x : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch) (h : ∀ o ∈ Z \ Z₀, ∃ y, x - d y ∈
      Submodule.span R {x | ∃ s, ∃ f ∈ vanishingSectionsValued R Z₀ Z 𝒮, (∀ a : G, ↑a ∈ Z \ Z₀ → ρ a = ρ o → f a = 0) ∧ of _ s f = x}) : ∃ y, d y = x := by
  have (W : Set (G ⧸ H)) (w : IsClopen W) : ∃ E : Module.End R (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch, (∀ x, d (E x) = E (d x)) ∧
      ∀ s, ∀ f ∈ vanishingSectionsValued R Z₀ Z 𝒮, E (of _ s f) = of _ s (cosetTruncation (R := R) (ρ ⁻¹' Wᶜ) f) := by
    have m : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id (cosetTruncation (R := R) (ρ ⁻¹' Wᶜ)) := by
      refine ⟨fun _ _ => rfl, fun _ _ => .of_comb (by simp), fun γ _ _ f m => funext fun a => ?_, fun _ _ _ => cut_mem F cρ w.compl, by simp +contextual [csW]⟩
      obtain ⟨C, le, -, h⟩ := supp F m
      by_cases z : f ((ι γ)⁻¹ * a) = 0
      · simp [csW, z]
      · simp [csW, ← inv γ _ (le ((h _).2 z))]
    exact ⟨_, (m.isHom v v).comm, fun s f k => by rw [m.map_of k, List.map_id]⟩
  choose! E Ed Eo using this
  obtain ⟨C, le, c, z⟩ : ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ W, IsClopen W → MapsTo ρ C W → E W x = 0 := by
    refine Sys.Ch.ind (fun s f m => ?_) (fun x y ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, union_subset a a', b.union b', fun W w l => ?_⟩) x
    · obtain ⟨C, le, c, h⟩ := supp F m
      refine ⟨C, le, c, fun W w l => ?_⟩
      rw [Eo W w s f m, show cosetTruncation (R := R) (ρ ⁻¹' Wᶜ) f = 0 from funext fun a => by simpa [h] using mt (@l a), of_zero]
    · rw [mapsTo_union] at l; rw [map_add, c W w l.1, c' W w l.2, add_zero]
  suffices ∃ W, IsClopen W ∧ MapsTo ρ C W ∧ ∃ y, d y = x - E W x by obtain ⟨W, w, l, h⟩ := this; rwa [z W w l, sub_zero] at h
  refine c.induction_on ⟨∅, isClopen_empty, by simp, 0, ?_⟩ (fun _ _ h ⟨W, w, l, e⟩ => ⟨W, w, l.mono_left h, e⟩)
    (fun _ _ ⟨V, u, l, y, e⟩ ⟨W, w, k, y', e'⟩ => ⟨_, u.union w, l.union_union k, y + E V y', ?_⟩) fun o m => ?_
  · simp [show E ∅ = 1 from hom_ext fun s _ f m => (Eo _ isClopen_empty s f m).trans (congrArg (of _ s) (by ext; simp))]
  · have : E (V ∪ W) = E V * E W := hom_ext fun s _ f m => by
      rw [Module.End.mul_apply, Eo _ (u.union w) s f m, Eo W w s f m, Eo V u s _ (cut_mem F cρ w.compl m)]
      exact congrArg _ (funext fun a => by by_cases h : ρ a ∈ V <;> simp [h])
    simp [this, Ed V u, e, e']
  obtain ⟨y, h⟩ := h o (le m)
  have : ∀ᶠ W in (𝓝 (ρ o)).smallSets, IsClopen W → E W (x - d y) = x - d y := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b => (a.and b).mono fun W h w => by rw [map_add, h.1 w, h.2 w])
      (fun _ _ _ a => a.mono fun W h w => by rw [map_smul, h w]) h
    rintro _ ⟨s, f, m, z, rfl⟩
    obtain ⟨C, le, c, h⟩ := supp F m
    refine eventually_smallSets.2 ⟨_, (c.image_of_continuousOn (cρ.mono le)).isClosed.compl_mem_nhds ?_, fun W l w => (Eo W w s f m).trans (congrArg _ (funext fun a => ?_))⟩
    · rintro ⟨⟨a⟩, m, e⟩; exact (h a).1 m (z a (le m) e)
    · rw [cosetTruncation_apply, ite_eq_left_iff, not_imp_comm]; exact fun n k => l k ⟨_, (h a).2 (Ne.symm n), rfl⟩
  obtain ⟨V, ⟨k, op⟩, e⟩ := (nhds_basis_opens _).smallSets.eventually_iff.1 this
  obtain ⟨W, c, op, k, l⟩ := exists_between F.tower isCompact_singleton op (singleton_subset_iff.2 k)
  refine ⟨_, cρ.mono le o m (op.mem_nhds (k rfl)), W, ⟨c.isClosed, op⟩, fun _ => id, y - E W y, ?_⟩
  have := e l ⟨c.isClosed, op⟩
  simp only [map_sub, Ed W ⟨c.isClosed, op⟩] at this ⊢
  linear_combination (norm := abel) this

theorem restrict [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [SigmaCompactSpace Q] [LocallyCompactSpace Q] (ν : AddChar Q G)
    (c : Continuous ν) (cpt : IsCompact {q | ν q ∈ H}) (triv : ∀ q h, χ ⟨ν q, h⟩ = 1) (a : G) (cl : IsClosed C)
    (e : (range fun q => ↑(a * ν q)) = C ∩ (Z \ Z₀)) (φ : Q → M) :
    (∃ f ∈ vanishingSectionsValued R Z₀ Z 𝒮, (fun q => f (a * ν q)) = φ) ↔ IsSch univ φ ∧ ∀ q l, ν l ∈ H → φ (q + l) = φ q := by
  let θ (q : Q) : G ⧸ H := ↑(a * ν q)
  have l : IsLocallyClosed (range θ) := e ▸ cl.isLocallyClosed.inter (F.cl.isLocallyClosed.inter F.cl₀.isOpen_compl.isLocallyClosed)
  have o : ∀ q, 𝓝[range θ] θ q ≤ .map θ (𝓝 q) :=
    have : SigmaCompactSpace (Multiplicative Q) := ‹SigmaCompactSpace Q›
    open_orbit ν.toMonoidHom c a l
  have eq {x y} (h : θ x = θ y) : ∃ l, ν l ∈ H ∧ x + l = y :=
    ⟨-x + y, by simpa [ν.map_add_eq_mul, ν.map_neg_eq_inv, mul_assoc] using QuotientGroup.eq.1 h, by simp⟩
  have inv {N : Type} [MulAction Rˣ N] {f : G → N} (k : ∀ a (h : H), f (a * h) = χ h • f a) (q l) (m : ν l ∈ H) : f (a * ν (q + l)) = f (a * ν q) := by
    rw [ν.map_add_eq_mul, ← mul_assoc, k _ ⟨_, m⟩, triv, one_smul]
  constructor
  · rintro ⟨f, m, rfl⟩
    obtain ⟨K, le, k, h⟩ := supp F m
    obtain ⟨D, d, le⟩ := exists_over o (k.inter_left cl) ((inter_subset_inter_right _ le).trans e.ge)
    refine ⟨⟨?_, .of_support_subset_isCompact (d.add cpt) fun q n => ?_, subset_univ _⟩, inv (eqv F m)⟩
    · obtain ⟨g, m, rfl⟩ := m
      convert ((F.mem g).1 m.1).lc.comp_continuous (c.const_mul a) with q
      exact (cosetTruncation_apply _ _ _).trans (if_pos (e.le ⟨q, rfl⟩).2.1)
    · obtain ⟨x, m, h⟩ := le ⟨(e.le ⟨q, rfl⟩).1, (h _).2 n⟩
      exact ⟨x, m, eq h⟩
  rintro ⟨s, i⟩
  obtain ⟨u, lc, hu, -⟩ := (F.tower.exists_sec (H := H) ‹_›).choose_spec.exists_unit F.lc
  replace hu (a) (h : H) : u (a * h) = χ h • u a := hu a h
  obtain ⟨ψ, s, i, hψ⟩ : ∃ ψ : Q → M, IsSch univ ψ ∧ (∀ q l, ν l ∈ H → ψ (q + l) = ψ q) ∧ ∀ q, φ q = u (a * ν q) • ψ q :=
    ⟨_, s.smul ((lc.comp_continuous (c.const_mul a)).comp (·⁻¹.1)), fun q l m => by simp [i q l m, inv hu q l m],
      fun q => by simp [Units.smul_def, smul_smul]⟩
  have (r : M) : ∃ f ∈ vanishingSectionsValued R Z₀ Z 𝒮, ∀ q, f (a * ν q) = if ψ q = r then u (a * ν q) • r else 0 := by
    obtain rfl | n := eq_or_ne r 0; exact ⟨0, by simp⟩
    obtain ⟨W, c, o, l, k⟩ := exists_between F.tower ((s.fibre n).compact.image (f := θ) (QuotientGroup.continuous_mk.comp (c.const_mul a)))
      ((isOpen_interior (s := {x | x ∈ range θ → x ∈ θ '' (ψ ⁻¹' {r})})).sdiff F.cl₀) <| image_subset_iff.2 fun q m =>
        ⟨mem_interior_iff_mem_nhds.2 (mem_inf_principal.1 (o q (image_mem_map ((s.fibre n).isOpen.mem_nhds m)))), (e.le ⟨q, rfl⟩).2.2⟩
    refine ⟨_, Submodule.mem_map_of_mem ⟨(F.mem _).2 (ind_cut (f := fun b => u b • r) (fun b h => by rw [hu, smul_eq_mul, mul_smul]) (lc.comp (· • r)) c o),
      fun b m => (cosetTruncation_apply _ _ b).trans (if_neg fun h => (k h).2 m)⟩, fun q => ?_⟩
    have : ↑(a * ν q) ∈ W ↔ ψ q = r := ⟨fun h => by
      obtain ⟨x, m, h⟩ := interior_subset (k h).1 ⟨q, rfl⟩
      obtain ⟨l, hl, rfl⟩ := eq h
      exact (i x l hl).trans m, fun h => l ⟨q, h, rfl⟩⟩
    simp only [cosetTruncation_apply, this, (e.le ⟨q, rfl⟩).2.1, if_true]
  choose f m h using this
  exact ⟨∑ r ∈ s.finite.toFinset, f r, sum_mem fun r _ => m r, funext fun q => by simp [h, hψ]⟩

omit F in
theorem valid_fib [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] (Λ : AddSubgroup Q) {τ : Γ → Q}
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (mul : ∀ γ γ', τ (γ * γ') = τ γ + τ γ') : (fib R I Λ τ M).Valid :=
  have : τ 1 = 0 := by simpa using mul 1 1
  ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [fib, this], by simp [fib, mul, sub_sub], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun γ _ φ m => mem_fibSub R |>.2 ⟨(mem_fibSub R |>.1 m).1.precomp (Homeomorph.subRight (τ γ)).isClosedEmbedding,
      fun l hl x => by simpa [fib, add_sub_right_comm] using (mem_fibSub R |>.1 m).2 l hl (x - τ γ)⟩,
    fun _ _ f (m : f = 0) => m ▸ rfl⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FibA
