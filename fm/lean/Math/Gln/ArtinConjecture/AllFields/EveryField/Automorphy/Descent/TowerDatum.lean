import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.RealSubfield
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.TriangularForm
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Clifford
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open ArtinSoluble ArtinSoluble.L NumberField Gal
open LimitField (ofField)
open scoped Matrix
variable {p w : ℕ} [hp : Fact p.Prime] {C : Const p} {M k k' K : DworkFamily.St.Fld} [NumberField M] [NumberField k] [NumberField k'] [NumberField K]
  {P F : LimitField p} {g g₀ : 𝔾 p} {𝒦 : PField p} {T T' : Finset ℕ}

def onG {n : ℕ} (r : DworkFamily.St.Rep p n) (g : 𝔾 p) : Matrix (Fin n) (Fin n) (PadicAlgCl p) := (r (toAbsoluteGalois p g)).val

section
variable {r} (el : Eligible C k w r)
include el

def hom : (ofField p k).toSubgroup →* Mat (2 * C.b) (PadicAlgCl p) :=
  (Units.coeHom _).comp (.mk' (fun g => r (toAbsoluteGalois p g)) fun a b => by rw [Subgroup.coe_mul, map_mul]; exact el.rep.1 _ a.2 _ b.2)
theorem hom_cont : Continuous (hom el) := el.rep.2.comp_continuous ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) fun g => g.2
theorem galoisRep_mul_of_mem_ofField {a b} (x : a ∈ ofField p k) (y : b ∈ ofField p k) : onG r (a * b) = onG r a * onG r b := by
  unfold onG; rw [map_mul, el.rep.1 (toAbsoluteGalois p a) x (toAbsoluteGalois p b) y, Units.val_mul]

theorem galoisRep_unramified_outside_p {v : Place p} (o : v ∉ pPlaces p) (i : g ∈ v.I) (m : g ∈ ofField p k) : onG r g = 1 := by
  obtain e | ⟨u, e, i⟩ := inertia_cases i
  · rw [onG, e, ← map_one (toAbsoluteGalois p)]; exact map_one (hom el)
  · exact congrArg Units.val (el.unr u.1 u.2 (fun m => o (e.trans (by rw [QPlace.char_eq_of_mem hp.1 m]))) _ ⟨i, m⟩)

theorem isLiftQ_galoisRep_comp {G : Type} [Group G] [TopologicalSpace G] (f : G →* 𝔾 p) (c : Continuous f) (m : ∀ g, f g ∈ ofField p k)
    (e : ∀ g, (p : ℤ_[p]) ∣ eps p (f g) - 1) : IsLiftQ fun g => onG r (f g) :=
  ⟨fun a b => by rw [map_mul, galoisRep_mul_of_mem_ofField el (m a) (m b)], (hom_cont el).comp (c.subtype_mk m), fun g => el.res _ (m g) (e g)⟩

theorem galoisRep_conj_self_dual {X : Type} (f : X → 𝔾 p) (m : ∀ x, f x ∈ ofField p k) :
    Conj (fun x => (onG r (f x)⁻¹)ᵀ) fun x => onG r ((complexConjugation p)⁻¹ * f x * complexConjugation p) := by
  obtain ⟨u, e⟩ := conj_eq el.dual
  refine ⟨_, u⁻¹.isUnit, fun x => ?_⟩
  rw [c_inv, Units.mul_inv_eq_iff_eq_mul]
  simpa only [onG, map_mul, map_inv, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat] using e ⟨toAbsoluteGalois p (f x), m x⟩

theorem galoisRep_conj_inner {X : Type} (f : X → 𝔾 p) (m : ∀ x, f x ∈ ofField p k) (h : g ∈ ofField p k) :
    Conj (fun x => onG r (g⁻¹ * f x * g)) fun x => onG r (f x) :=
  ⟨onG r g⁻¹, Units.isUnit _, fun x => by
    rw [← galoisRep_mul_of_mem_ofField el (mul_mem (mul_mem (inv_mem h) (m x)) h) (inv_mem h), mul_inv_cancel_right, galoisRep_mul_of_mem_ofField el (inv_mem h) (m x)]⟩

theorem disjoint {L : LimitField p} (s : Steps T T' P F) (pT : p ∈ T') (le : L ≤ ofField p k) (u : ∀ w ∉ above p T', w.I ≤ L.toSubgroup)
    (m : g ∈ P) (l : g ∈ L) : ∃ x ∈ L ⊓ F, eps p x = eps p g ∧ onG r x = onG r g := by
  obtain ⟨x, f, h⟩ := Steps.disjoint s g m
  have key (H : Subgroup (𝔾 p)) (c : IsClosed (H : Set (𝔾 p))) (k : ∀ w ∉ pPlaces p, ∀ y ∈ w.I, y ∈ L → y ∈ H) : x⁻¹ * g ∈ H :=
    (ramKer_le_iff (S := above p T') (fun _ _ _ m => by simpa [above] using m) c).2 (fun w o y m => k w (fun e => o ⟨p, pT, e⟩) y m.1 (u w o m.1)) h
  have a := key L L.isClosed fun _ _ _ _ => id
  have b := key (epsKer p) ((isClosed_singleton (x := 1)).preimage (eps p).continuous) fun _ o _ i _ => Place.eps_eq_one_of_mem_I o i
  obtain ⟨y, (c : onG r y = 1), (e : y.1 = _)⟩ := key ((hom el).ker.map (Subgroup.subtype _))
    (((isClosed_singleton (x := 1)).preimage (hom_cont el)).isCompact.image continuous_subtype_val).isClosed
    fun _ o y i m => ⟨⟨y, le m⟩, galoisRep_unramified_outside_p el o i (le m), rfl⟩
  have xl : x ∈ L := Place.Aux.mem (p := p) (H := L.toSubgroup) l (Place.Aux.sy a)
  exact ⟨x, ⟨xl, f⟩, by simpa [inv_mul_eq_one] using b, by rw [← mul_inv_cancel_left x g, ← e, galoisRep_mul_of_mem_ofField el (le xl) y.2, c, mul_one]⟩

theorem span (su : Suits p M k k') (lt : p < C.N) {S} (h : ∀ g ∈ ofField p M ⊓ ofField p k, eps p g = 1 → onG r g ∈ S) :
    Submodule.span (PadicAlgCl p) S = ⊤ := by
  have := normal_of (p := p) su.normal
  refine top_unique ((clifford (ρ := hom el) (H := (ofField p M).toSubgroup.subgroupOf _) (Γ := ((ofField p M).toSubgroup ⊓ epsKer p).subgroupOf _)
    (top_unique (el.irr.ge.trans (Submodule.span_mono ?_))) C.prime inferInstance inferInstance ?_ ?_ ?_).ge.trans (Submodule.span_mono ?_))
  · rintro _ ⟨⟨g, m⟩, rfl⟩
    obtain ⟨g, rfl⟩ := toAbsGaloisRat_surjective (p := p) g
    exact ⟨⟨g, m⟩, rfl⟩
  · refine (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) ((ofField p M).toSubgroup.relIndex_dvd_index_of_normal _)).trans_lt ?_
    rw [index_of]; exact su.lt.trans lt
  · exact fun a x b y => ⟨(mul_mem (mul_mem x y) (inv_mem (mul_mem y x)) :), show eps p (a.1 * b * (b.1 * a)⁻¹) = 1 by
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, mul_comm]⟩
  · intro g m
    obtain ⟨u, e⟩ := exists_root (by have := C.B.seven_le; omega) C.prime lt (eps p g)
    obtain ⟨x, a, b, rfl⟩ := su.onto u
    exact ⟨⟨x, b⟩, a, (mul_mem (inv_mem (pow_mem a (2 * C.b + 1))) (show g.1 ∈ ofField p M from m) :), show eps p ((x ^ (2 * C.b + 1))⁻¹ * g) = 1 by simp [e]⟩
  · rintro _ ⟨g, rfl⟩
    exact h g.1 ⟨g.2.1, g.1.2⟩ g.2.2
end

theorem exists_pin (D : Setting p) {v : D.K.Prime} (h : D.B.place g = v.place) (e : D.𝒦 g = 𝒦) :
    ∃ e : 𝒦.fixingSubgroup ≃ₜ* Dec v, ∀ s, (e s).1.1 = D.B.dec g s := by
  subst e
  have m (s) : D.loc g s ∈ Dec v := show _ ∈ v.place.D from h ▸ D.loc_mem s
  let e := MulEquiv.ofBijective ((D.loc g).toMonoidHom.codRestrict _ m) ⟨fun s t e => Subtype.ext (D.B.dec_injective g (congrArg (·.1.1) e)),
    fun x => (D.exists_loc (g := g) (x := x.1) (h ▸ x.2) (D.K_le_F x.1.2)).imp fun _ e => Subtype.ext (Subtype.ext e)⟩
  have c : Continuous e.toEquiv := (D.loc g).continuous.subtype_mk m
  have : CompactSpace (D.𝒦 g).fixingSubgroup := isCompact_iff_compactSpace.1 (D.𝒦 g).fixingSubgroup_isClosed.isCompact
  exact ⟨⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

theorem up_iff (D : Setting p) {v : D.K.Prime} (h : D.B.place g = v.place) : up v ↔ g ∈ D.B.LimitFieldOfE := by
  rw [← D.E_eq, ← D.place_mem_P, h]; simp [up]

theorem side_eq (B : ArtinSoluble.L.Base p) {a} (h : ∀ s ∈ (B.fld F g).fixingSubgroup, B.dec a s = B.dec g s) : g ∈ B.LimitFieldOfE ↔ a ∈ B.LimitFieldOfE := by
  obtain ⟨x, i, m, ne⟩ := B.exists_ell_ne F (B.place_mem g)
  obtain ⟨s, rfl⟩ := B.mem_D.1 (Place.I_le_D _ i)
  have e (g) : B.ell (B.toZ.dec 1 s) = B.sign g • B.ell (B.dec g s) := by rw [← B.ell_conj, B.conj_dec]
  have := (e a).symm.trans (e g)
  rw [h s ((mem_fld B).2 m)] at this
  by_cases x : g ∈ B.LimitFieldOfE <;> by_cases y : a ∈ B.LimitFieldOfE <;> simp [Base.sign, x, y, CharZero.neg_eq_self_iff, CharZero.eq_neg_self_iff, ne] at this ⊢

variable [IsCMField k]

theorem exists_setting (hk : IsGround C k) (su : Suits p M k k') (ge : k' ≤ K) (le : K ≤ M ⊔ k') (hP : IsPlus k P) (FP : F ≤ P)
    (fx : IsFixedField F.toSubgroup) (real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F) (onto : ∀ u, ∃ g ∈ ofField p M ⊓ ofField p k ⊓ F, eps p g = u)
    (loc : ∀ g, ∃ a, C.B.place a = C.B.place g ∧ C.B.fld F a = 𝒦) (pl : Plain 𝒦) (deg : 100 * (3 * C.N) ^ 4 ≤ Module.finrank ℚ_[p] 𝒦)
    (inM : ∀ s ∈ 𝒦.fixingSubgroup, ∀ g, C.B.dec g s ∈ ofField p M) :
    ∃ D : Setting p, D.toConst = C ∧ D.F = F ∧ D.L₀ = ofField p M ⊓ ofField p k ⊓ F ∧ D.K.K = ofField p K ⊓ F := by
  have odd : p ≠ 2 := by have := C.B.seven_le; omega
  have nM := normal_of (p := p) su.normal
  have nk := normal_of (p := p) hk.abelian.to_normal
  have Kk {g} (m : g ∈ ofField p K) := (su.mu g).1 (of_le ge m)
  have kE {g} (m : g ∈ ofField p k) : g ∈ C.E.E := C.E_eq ▸ (hk.le g m).1
  have dk {g s} (m : C.B.dec g s ∈ F) := hP.mem_k hk (FP m) C.B.auxElement_mem_limitFieldOfE
  refine ⟨{
    toConst := C, F, real, L₀ := ofField p M ⊓ ofField p k ⊓ F
    K := ⟨ofField p K ⊓ F, odd, fun g m => kE (Kk m.1).1, fun g m => (Kk m.1).2⟩
    sgn_F := fun g m => hP.sgn hk (FP m)
    k_le_E₀ := fun g m => (hk.le g (hP.mem_k hk (FP m.1) (C.E_eq ▸ m.2))).2.1
    fixed := fun g e => ⟨⟨fixed_of M g e, fixed_of k g e⟩, fx g e⟩
    galois := ⟨fun _ m => m.2, fun g a x b => ⟨⟨nM.conj_mem x b.1.1 g, nk.conj_mem x b.1.2 g⟩, mul_mem (mul_mem a b.2) (F.inv_mem a)⟩⟩
    L₀_le_E := fun g m => kE m.1.2
    coprime := fun d => ?_
    eps_onto := onto
    K_le_F := inf_le_right
    K_mu := fun g m => by rw [hk.a, pow_one]; exact (Kk m.1).2
    mem_K := fun g m e => ⟨mem_of.2 (IntermediateField.fixingSubgroup_le le
      (IntermediateField.fixingSubgroup_sup.ge ⟨m.1.1, (su.mu g).2 ⟨m.1.2, by simpa [hk.a] using e⟩⟩)), m.2⟩
    dec_mem := fun g s m => ⟨⟨?_, dk m⟩, m⟩
    eps_loc := fun g u => ?_
    deg_ge := fun g => ?_ }, rfl, rfl, rfl, rfl⟩
  · change p ∣ ((ofField p M).toSubgroup ⊓ (ofField p k).toSubgroup ⊓ F.toSubgroup).relIndex F at d
    rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_inf_mul_relIndex] at d
    obtain d | d := hp.1.dvd_mul.1 d <;> replace d := d.trans (Subgroup.relIndex_dvd_index_of_normal ..) <;> rw [index_of] at d
    · exact su.lt.not_ge (Nat.le_of_dvd Module.finrank_pos d)
    · exact hk.coprime d
  all_goals obtain ⟨a, e, rfl⟩ := loc g
  · obtain ⟨t, e⟩ := (C.B.mem_D (g := a) (x := C.B.dec g s)).1 (e ▸ C.B.mem_D.2 ⟨s, rfl⟩)
    exact e ▸ inM t ((mem_fld _).2 (e ▸ m)) a
  · rw [hk.a, pow_one]
    refine ⟨fun d => ?_, fun ⟨s, m, e⟩ => by rw [← e, eps_dec]; exact ((hk.loc g s).1 (dk m)).2⟩
    obtain ⟨s, m, -, no⟩ := pl.ex
    obtain ⟨x, m, rfl⟩ := eps_onto odd (H := (C.B.place a).D ⊓ F) ((Place.isClosed_D _).inter F.isClosed) ⟨C.B.mem_D.2 ⟨s, rfl⟩, (mem_fld _).1 m⟩
      (by rw [eps_dec]; exact pl.mu s m) (by rwa [eps_dec]) d
    rw [e] at m
    obtain ⟨t, rfl⟩ := C.B.mem_D.1 m.1
    exact ⟨t, m.2, rfl⟩
  · rwa [C.B.finrank_fld, ← e, ← C.B.finrank_fld]

theorem fits {D : Setting p} {r} (hk : IsGround D.toConst k) (el : Eligible D.toConst k w r) (hP : IsPlus k P) (FP : D.F ≤ P)
    (e₀ : g₀ ∈ D.B.LimitFieldOfE) (m₀ : D.Moves g₀) (loc : ∀ g, ∃ a, D.B.place a = D.B.place g ∧ D.𝒦 a = 𝒦 ∧ (D.sgn g = 1 → g₀⁻¹ * a ∈ P))
    (sp : Submodule.span (PadicAlgCl p) (onG r '' D.Γ) = ⊤) : Fits D 𝒦 (fun s => onG r (D.B.dec g₀ s)) (onG r) := by
  have Kk {g} (m : g ∈ D.K.G) := hP.mem_k hk (FP (D.K_le_F m)) (D.E_eq ▸ D.K.le m)
  have dk {g : D.K.G} {a s} (e : D.B.dec a s = g) (b) : D.B.dec b s ∈ ofField p k := (hk.loc b s).2 ((hk.loc a s).1 (e ▸ Kk g.2))
  refine ⟨isLiftQ_galoisRep_comp el D.K.G.subtype continuous_subtype_val (fun g => Kk g.2) fun g => D.K.mu _ g.2, fun _ o g m => galoisRep_unramified_outside_p el o m.1 (Kk m.2), sp,
    fun v => ?_, {a | g₀⁻¹ * a ∈ P}, ?_, fun U v => ?_⟩
  · obtain ⟨a, -, e⟩ := D.B.exists_place v.1.2
    have ne : D.sgn a ≠ 1 := fun s => v.2 (e ▸ D.place_mem_V.2 s)
    choose σ hσ using fun g : Dec v.1.1 => (D.B.mem_D (g := a) (x := g.1)).1 (e ▸ g.2)
    let τ (b g) : (D.B.fld (ofField p k) b).fixingSubgroup := ⟨σ g, (mem_fld _).2 (dk (hσ g) b)⟩
    have dg (g) (i : g.1.1 ∈ v.1.1.place.I) : HasDeg (σ g) 0 := (D.B.dec_mem_I (g := a)).1 (by rwa [hσ, e])
    have ep (g) : epsL (σ g) = D.K.ε g.1 := by rw [← eps_dec D.B a, hσ]; rfl
    have key {T} := exists_triangular_conj (T := T) v.1.2 (isLiftQ_galoisRep_comp el (D.K.G.subtype.comp (Dec v.1.1).subtype) (continuous_subtype_val.comp continuous_subtype_val)
      (fun g => Kk g.1.2) fun g => D.K.mu _ g.1.2) (fun i => if up v.1.1 then D.h i else -D.h i) fun i j => by
        have d (i) : 2 ∣ D.h i := (Int.natCast_dvd_natCast.2 (dvd_of_mul_right_dvd D.dvd_κ)).mul_right _
        have := d i; have := d j
        split_ifs <;> omega
    by_cases u : up v.1.1
    · obtain ⟨T, c, tri, wt⟩ := el.ord a ((up_iff D e).1 u) ne
      refine key (T := fun g => T (τ a g)) ?_ (fun g i j o => tri _ i j (by simpa [Out, u] using o)) fun g m i => by rw [wt (τ a g) (dg g m), if_pos u, ← ep]
      convert conj_comp (τ a) c using 2 with g
      exact congrArg (onG r) (hσ g).symm
    · obtain ⟨T, c, tri, wt⟩ := el.ord (a * complexConjugation p) ((mul_complexConjugation_mem_iff_notMem _).2 (mt (up_iff D e).2 u)) (by simpa [hk.real] using ne)
      refine key (T := fun g => (T (τ _ g⁻¹))ᵀ) ?_ (fun g i j o => tri _ j i (by simpa [Out, u] using o)) fun g m i => by
        rw [Matrix.transpose_apply, wt (τ _ g⁻¹) (dg g⁻¹ (v.1.1.place.I.inv_mem m)), if_neg u]; simp [τ, ep, toQ_inv]
      have := conj_trans (z := fun g => T (τ _ g⁻¹)) (galoisRep_conj_self_dual el (fun g : Dec v.1.1 => g⁻¹.1.1) fun g => Kk g⁻¹.1.2) (by
        convert conj_comp (fun g => τ _ g⁻¹) c using 2 with g
        rw [← hσ, ← dec_mul]; rfl)
      simpa using conj_transpose this
  · have (v : InV D) : ∃ e : 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1, IsPin D e ∧ ∃ a, g₀⁻¹ * a ∈ P ∧ ∀ s, (e s).1.1 = D.B.dec a s := by
      obtain ⟨g, -, h⟩ := D.B.exists_place v.1.2
      obtain ⟨a, pl, f, m⟩ := loc g
      specialize m (D.place_mem_V.1 (h ▸ v.2))
      obtain ⟨e, he⟩ := exists_pin D (pl.trans h) f
      exact ⟨e, ⟨a, pl.trans h, by simpa using hP.moves hk m₀ m, f, he⟩, a, m, he⟩
    choose e pin mem using this
    exact ⟨e, pin, mem, fun g (m : _ ∈ P) γ f => show _ ∈ P by rw [← mul_assoc]; exact mul_mem m (FP f), id⟩
  · obtain ⟨a, (m : _ ∈ P), e⟩ := U.mem v
    have ua : up v.1.1 ↔ a ∈ D.B.LimitFieldOfE := by
      obtain ⟨g, h, -, rfl, f⟩ := U.pin v
      exact (up_iff D h).trans (side_eq (F := D.F) _ fun s m => (e ⟨s, m⟩).symm.trans (f _))
    have key (a) (m : g₀⁻¹ * a ∈ P) (l : a ∈ D.B.LimitFieldOfE) : Conj (fun s : 𝒦.fixingSubgroup => onG r (D.B.dec a s)) fun s => onG r (D.B.dec g₀ s) := by
      simpa only [← dec_mul, mul_inv_cancel_left] using galoisRep_conj_inner el _ (fun s => dk (e s).symm g₀) (hP.mem_k hk m (mul_mem (inv_mem e₀) l))
    by_cases u : up v.1.1
    · simpa only [EveryFieldAutomorphy.side, if_pos u, e] using key a m (ua.1 u)
    · simp only [EveryFieldAutomorphy.side, if_neg u, InvMemClass.coe_inv, e]
      refine conj_trans (galoisRep_conj_self_dual el _ fun s => dk (e s).symm a) ?_
      simpa only [dec_mul] using key (a * complexConjugation p) (by
        rw [← mul_assoc]; exact mul_mem m (hP.mem.2 (.inr (by rw [complexConjugation_sq₂]; exact one_mem _)))) ((mul_complexConjugation_mem_iff_notMem _).2 (mt ua.2 u))

end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
