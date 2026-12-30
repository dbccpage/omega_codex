import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.CharacterLists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.L.Purity₂.Gen
variable {p : ℕ} [hp : Fact p.Prime] {C ι : Type} [NontriviallyNormedField C] {Z : Sys p C} {N M L : Subgroup (𝔾 p)} {S T F : Set (Place p)}
  {χ ψ η : 𝔾 p → Cˣ}

section
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] {y : 𝔾 p → A}

theorem hmono (h : IsHom L S y) (a : M ≤ L) (b : S ⊆ T) : IsHom M T y :=
  ⟨fun _ i _ j => h.add _ (a i) _ (a j), h.cont.mono a, fun w n g i j => h.unr w (mt (@b w) n) g i (a j)⟩

noncomputable def toContinuousMonoidHom₂ (h : IsHom L S y) : L →ₜ* Multiplicative A := ⟨.mk' (fun g => .ofAdd (y g)) fun a b => h.add _ a.2 _ b.2, h.cont.restrict⟩
end

theorem t1 : Toral L S F (1 : 𝔾 p → Cˣ) := ⟨Unit, inferInstance, 0, 1, ⟨by simp, continuousOn_const, by simp⟩, by simp [TrivAt], rfl⟩

theorem toral_twist [Fintype ι] {y} (h : IsHom L S y) (θ : Disc p C ι) : Toral L S ∅ (tw y θ) := ⟨ι, ‹_›, y, θ, h, fun _ => False.elim, rfl⟩

theorem toral_tw_of_isHom {y : 𝔾 p → ℤ_[p]} (h : IsHom L S y) (θ : Chars _ C) : Toral L S ∅ (tw y θ) :=
  toral_twist (ι := Unit) (y := fun g _ => y g) ⟨fun a i b j => funext fun _ => h.add a i b j, continuousOn_pi.2 fun _ => h.cont,
    fun w n g i j => funext fun _ => h.unr w n g i j⟩ (θ.comp (Aux.mulHom (Pi.evalAddMonoidHom _ ()) (continuous_apply _)))

theorem tmono (h : Toral L S F ψ) (a : M ≤ L) (b : S ⊆ T) : Toral M T ∅ ψ := by obtain ⟨_, _, y, θ, h, -, rfl⟩ := h; exact toral_twist (hmono h a b) θ

theorem toral_restrict (h : Toral L S F ψ) (a : M ≤ L) : Toral M S F ψ :=
  let ⟨ι, f, y, θ, h, t, e⟩ := h; ⟨ι, f, y, θ, hmono h a le_rfl, fun w m g i j => t w m g i (a j), e⟩

theorem toral_inv₂ (h : Toral L S ∅ ψ) : Toral L S ∅ ψ⁻¹ := by obtain ⟨_, _, y, θ, h, -, rfl⟩ := h; exact toral_twist h θ⁻¹

theorem tmul (h : Toral L S ∅ χ) (k : Toral L S ∅ ψ) : Toral L S ∅ (χ * ψ) := by
  obtain ⟨I, _, y, θ, h, -, rfl⟩ := h
  obtain ⟨J, _, z, η, k, -, rfl⟩ := k
  let π {A : Type} (f : A → I ⊕ J) := Aux.mulHom (LinearMap.funLeft ℤ ℤ_[p] f).toAddMonoidHom (continuous_pi fun _ => continuous_apply _)
  exact toral_twist (y := fun g => Sum.elim (y g) (z g)) ⟨fun a i b j => by rw [h.add a i b j, k.add a i b j, Sum.elim_add_add],
    continuousOn_pi.2 (Sum.forall.2 ⟨continuousOn_pi.1 h.cont, continuousOn_pi.1 k.cont⟩),
    fun w n g i j => by simp [h.unr w n g i j, k.unr w n g i j]⟩ (θ.comp (π .inl) * η.comp (π .inr))

theorem fin (h : Z.Ok L) : L.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ (L.quotient_finite_of_isOpen (Z.isOpen h))

theorem twist_restrict_of_wide (h : Z.Twist L S χ) (o : Z.Ok M) (w : Z.Wide M S) (a : M ≤ L) : Z.Twist M S χ :=
  ⟨o, h.level.mono a, h.sub, w, fun _ i _ j => h.isChar _ (a i) _ (a j), h.cont.mono a, fun g i => h.small g (a i), fun w n g i j => h.unr w n g i (a j)⟩

theorem twist_mono_level (h : Z.Twist L S χ) (l : IsLevel L T) (a : S ⊆ T) : Z.Twist L T χ :=
  { h with level := l, wide := Z.wide_mono h.wide h.ok h.ok le_rfl a, sub := h.sub.trans a, unr := fun w n => h.unr w (mt (@a w) n) }

def Moves (L : Subgroup (𝔾 p)) (S : Set (Place p)) (w : Place p) : Prop := ∃ (φ : _) (y : 𝔾 p → ℤ_[p]), w.IsFrob L φ ∧ IsHom L S y ∧ y φ ≠ 0

theorem exists_moves (o : Z.Ok L) (l : IsLevel Z.K T) (sub : Z.S₀ ⊆ T) :
    ∃ Q, IsPrimeSet Z.K Q ∧ (∀ w ∈ Q, Moves L Z.S₀ w) ∧ ∀ w ∈ T, Moves L Q w := by
  have le := rle (Z.reach o)
  choose φ hφ using Place.exists_isFrob Z.K
  have key : ∀ {S w} (F : Cl Z.K S →ₜ* Multiplicative ℤ_[p]), w ∉ S → F (cl Z.K S (φ w)) ≠ 1 → Moves L S w := fun {S w} F n ne => by
    obtain ⟨f, hf⟩ := Place.exists_isFrob ⟨L, Z.isOpen o⟩ w
    have h : IsHom Z.K S fun g => (F (cl Z.K S g)).toAdd := ⟨fun a i b j => by rw [cl_mul i j, map_mul]; rfl,
      continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (map_continuous (F.comp (toCl Z.K.toSubgroup S)))).congr fun g =>
        congrArg (fun x => (F x).toAdd) (cl_coe (S := S) g).symm), fun w n g i _ => by simp [cl_eq_one_of_mem_I n i]⟩
    refine ⟨f, _, hf, hmono h le le_rfl, fun z => ne ?_⟩
    obtain ⟨m, m0, -, hm⟩ := L.exists_pow_mem_of_index_ne_zero (fin o).1 (φ w)
    obtain ⟨g, k, e⟩ := hf.D_le (H := (toContinuousMonoidHom₂ h).ker.map (Subgroup.subtype _))
      (Z.K.isClosed.isClosedMap_subtype_val _ (isClosed_eq (toContinuousMonoidHom₂ h).continuous continuous_const))
      (fun g i => ⟨⟨g, le i.2⟩, h.unr w n g i.1 (le i.2), rfl⟩) ⟨⟨f, le hf.mem⟩, z, rfl⟩ ⟨pow_mem (hφ w).mem_D m, hm⟩
    obtain rfl : g = ⟨φ w, (hφ w).mem⟩ ^ m := Subtype.ext e
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, pow_eq_one_iff_left m0.ne'] at k; exact k
  obtain ⟨y, hy, g, gK, ge, g0⟩ := Z.moves
  obtain ⟨E, hE⟩ := Aux.exists_cl (toContinuousMonoidHom₂ hy) fun w n x i => hy.unr w n x i x.2
  obtain ⟨Q, aux, -, on⟩ := Aux.exists_onto (𝒜 := {a | y a ≠ 0}) (by have := Z.seven_le; omega) Z.complex l (Aux.Generates.of_mul fun a m => by
    by_cases z : y a = 0
    · exact ⟨g, ⟨gK, ge⟩, g0, by simpa [hy.add a m.1 g gK, z]⟩
    · exact ⟨a, m, z, by simpa [hy.add a m.1 a m.1]⟩)
  refine ⟨Q, aux.1, fun w m => ?_, fun w m => ?_⟩
  · obtain ⟨a, n, aK, e⟩ := aux.cl_frob m (hφ w)
    exact key E (fun h => Set.disjoint_left.1 aux.disjoint (sub h) m) (by rw [e _ sub, hE a aK]; exact n)
  · obtain ⟨F, e⟩ := on.frob_basis (fun _ : Unit => w) _ (fun _ => hφ w) (fun _ => m) (by simp) le_rfl
    exact key ((Aux.mulHom (Pi.evalAddMonoidHom (fun _ : Unit => ℤ_[p]) ()) (continuous_apply _)).comp F) (Set.disjoint_left.1 aux.disjoint m)
      fun z => one_ne_zero (α := ℤ_[p]) ((congrFun (e ()) ()).symm.trans z)

variable [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]

variable (p C) in
include hp in
theorem charZero : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective

variable (C) in
theorem exists_char {a : ℤ_[p]} (h : a ≠ 0) : ∃ θ : Chars (Multiplicative ℤ_[p]) C, θ (.ofAdd a) ≠ 1 := by
  have := charZero p C
  obtain ⟨n, h⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 h)
  rw [map_zero] at h
  obtain ⟨θ, e⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative (ZMod (p ^ n))) C (a := .ofAdd (a.toZModPow n)) h
  exact ⟨.comp ⟨θ, continuous_of_discreteTopology⟩ (Aux.red p n), e⟩

theorem root_char {ζ : Cˣ} {n : ℕ} (h : ζ ^ p ^ n = 1) :
    ∃ θ : Chars (Multiplicative ℤ_[p]) C, ∀ (a : ℤ_[p]) (m : ℕ), (p : ℤ_[p]) ^ n ∣ a - m → θ (.ofAdd a) = ζ ^ m :=
  ⟨.comp ⟨(AddChar.zmodChar _ h).toMonoidHom, continuous_of_discreteTopology⟩ (Aux.red p n), fun a m d => by
    rw [← Aux.toZModPow_eq_zero, map_sub, sub_eq_zero, map_natCast] at d
    rw [← AddChar.zmodChar_apply' h, ← d]; rfl⟩

theorem twist_mul₂ (h : Z.Twist L S χ) (k : Z.Twist L S ψ) : Z.Twist L S (χ * ψ) := by
  refine ⟨h.ok, h.level, h.sub, h.wide, isChar_mul₂ h.isChar k.isChar, h.cont.mul k.cont, fun g i j => ?_, fun w n g i j => by simp [h.unr w n g i j, k.unr w n g i j]⟩
  have a := h.small g i j
  have b := k.small g i j
  rw [show ((χ * ψ) g - 1 : C) = (χ g - 1) * (ψ g - 1) + (χ g - 1) + (ψ g - 1) by simp; ring]
  grw [IsUltrametricDist.norm_add_le_max, IsUltrametricDist.norm_add_le_max, norm_mul]
  exact max_lt (max_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a b.le) a) b

theorem twist_of_toral (h : Z.Twist L S χ) (k : Toral L S F ψ) : Z.Twist L S ψ := by
  obtain ⟨I, _, y, θ, k, -, rfl⟩ := k
  obtain ⟨r, -, r1, m⟩ := Chars.exists_ball (p := p) θ
  exact ⟨h.ok, h.level, h.sub, h.wide, fun a i b j => by simp [tw, k.add a i b j], θ.continuous.comp_continuousOn k.cont,
    fun _ _ _ => (m _ trivial).trans_lt r1, fun w n g i j => by simp [tw, k.unr w n g i j]⟩

theorem twist_mul_of_toral (h : Z.Twist L S χ) (k : Toral L S F ψ) : Z.Twist L S (χ * ψ) := twist_mul₂ h (twist_of_toral h k)

variable (h : Z.Twist L S χ) (o : Z.Ok N) (gal : Galois N L) (wd : Z.Wide N S) (u : UnramOutside L N S)
include h o gal wd u

theorem twist_of_charOf (le : N ≤ M) (r : Reach L M) (c : CharOf N M η) : Z.Twist M S η := by
  have ok := Z.admissibleMono o le ((Z.reach h.ok).trans r)
  refine ⟨ok, h.level.mono (rle r), h.sub, Z.wide_mono wd o ok le le_rfl, c.1, continuousOn_iff_continuous_restrict.2 ?_,
    fun g i j => ?_, fun w n g i j => c.2 g (u w n ⟨i, rle r j⟩)⟩
  · exact continuous_of_continuousAt_one (hom c.1) (continuousAt_const.congr (Filter.mem_of_superset
      (((Z.isOpen o).preimage continuous_subtype_val).mem_nhds N.one_mem) fun g m => (c.2 _ m).symm))
  have : (N.subgroupOf (L ⊓ Z.Kω)).Normal := ⟨fun a m b => gal.2 _ b.2.1 _ m⟩
  obtain ⟨n, e⟩ := Z.relIndexEqPowOfAdmissible o
  have d := Dvd.intro _ (Subgroup.relIndex_inf_mul_relIndex N L Z.Kω)
  rw [inf_eq_left.2 gal.1, e] at d
  have : η g ^ N.relIndex (L ⊓ Z.Kω) = 1 :=
    (map_pow (hom c.1) (⟨g, i⟩ : M) _).symm.trans (c.2 (g ^ N.relIndex (L ⊓ Z.Kω)) ((N.subgroupOf (L ⊓ Z.Kω)).pow_index_mem ⟨g, rle r i, j⟩))
  obtain ⟨θ, e⟩ := root_char (orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one this).trans d))
  obtain ⟨r, -, r1, m⟩ := Chars.exists_ball (p := p) θ
  simpa [e 1 1] using (m (.ofAdd 1) trivial).trans_lt r1

theorem twist_mul_charOf (le : N ≤ M) (r : Reach L M) (c : CharOf N M η) : Z.Twist M S (χ * η) :=
  have k := twist_of_charOf h o gal wd u le r c
  twist_mul₂ (twist_restrict_of_wide h k.ok k.wide (rle r)) k

theorem artin (ne : ∀ M η, N ≤ M → Reach L M → CharOf N M η → ∃ x, Inv M x ∧ Z.z M S (χ * η) x ≠ 0) {M'} (le : N ≤ M') (r : Reach L M)
    (c : CharOf N M η) [Fintype ι] {θ : ι → 𝔾 p → Cˣ} (l : Lists M' M θ) : ∃ c : C, ∃ g ∈ M,
    ∀ ψ : 𝔾 p → Cˣ, Toral M S (pPlaces p) ψ → ∀ x, Inv M x → Z.z M' S (χ * η * ψ) x = c * ψ g * ∏ i, Z.z M S (χ * (η * θ i) * ψ) x := by
  induction e : M'.relIndex M using Nat.strong_induction_on generalizing M M' η ι with | _ n ih => ?_
  subst e
  have := fin o
  have := Subgroup.finiteIndex_of_le le
  have lM := le.trans l.le
  have w := twist_mul_charOf h o gal wd u lM r c
  have ci := fun i => charOf_mul c (charOf_mono (l.char i) le le_rfl)
  by_cases one : M'.relIndex M = 1
  · obtain rfl := l.le.antisymm (Subgroup.relIndex_eq_one.1 one)
    refine ⟨1, 1, one_mem _, fun ψ t x _ => ?_⟩
    have : ∀ i, Z.z M' S (χ * (η * θ i) * ψ) = Z.z M' S (χ * η * ψ) := fun i => Z.congr (by simpa using (l.char i).2)
    simp [this, l.card, show ψ 1 = 1 from map_one (hom (twist_of_toral w t).isChar)]
  by_cases pr : (M'.relIndex M).Prime
  · have ok := Z.admissibleMono o le ((Z.reach w.ok).tail ⟨l.le, abel l⟩)
    obtain ⟨a, b, ab, g, hg, e⟩ := Z.artin w ok (Z.wide_mono wd o ok le le_rfl)
      (fun w n g i => le (u w n ⟨i.1, rle r i.2⟩)) pr ι θ l
    simp only [fun ψ i => show χ * η * ψ * θ i = χ * (η * θ i) * ψ by ac_rfl] at e
    obtain ⟨x, hx, n⟩ := PolyOn.exists_ne (fun i => (Z.isForm (twist_mul_charOf h o gal wd u lM r (ci i))).polyOn (pts Z.B M).zero_mem le_rfl)
      fun i => by simp only [zero_add]; exact ne M _ lM r (ci i)
    rw [zero_add] at n
    have a0 : a ≠ 0 := fun z => by simpa [z, ab.resolve_left (· z), Finset.prod_eq_zero_iff, n] using e 1 t1 x hx
    exact ⟨a⁻¹ * b, g, hg, fun ψ t x hx => by rw [mul_assoc a⁻¹, mul_assoc a⁻¹, ← e ψ t x hx, inv_mul_cancel_left₀ a0]⟩
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨K, a, b, rfl⟩ := between l hq d
  have := Subgroup.finiteIndex_of_le a
  obtain ⟨Q, A, _, _, i, j, e, l₁, l₂, he⟩ := split l a b
  obtain ⟨c₁, g, hg, e₁⟩ := ih _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero (rel_ne _ _)) d).lt_of_ne fun e => pr (e ▸ hq)) le
    (r.tail ⟨b, (abel l).trans a⟩) (charOf_mono c le_rfl b) l₁ rfl
  choose c₂ f hf e₂ using fun q => ih _ ((lt_mul_left (Nat.pos_of_ne_zero (rel_ne K M)) hq.one_lt).trans_eq
    (Subgroup.relIndex_mul_relIndex _ _ _ a b)) (le.trans a) r (ci (i q)) l₂ rfl
  let G : M := (Finset.univ.toList.map fun q => (⟨f q, hf q⟩ : M)).prod
  refine ⟨c₁ * ∏ q, c₂ q, g * G, mul_mem (b hg) G.2, fun ψ t x hx => ?_⟩
  have k : ψ G = ∏ q, ψ (f q) := (map_list_prod (hom (twist_of_toral w t).isChar) _).trans (by rw [List.map_map, Finset.prod_map_toList]; rfl)
  have : ∀ y, Z.z M S (χ * (η * θ (e y)) * ψ) = Z.z M S (χ * (η * θ (i y.1) * θ (j y.2)) * ψ) := fun y =>
    Z.congr fun g m => by simp [he y g m, mul_assoc]
  rw [e₁ ψ (toral_restrict t b) x fun g m => hx g (b m), (twist_of_toral w t).isChar _ (b hg) _ G.2, k, ← e.prod_comp, Fintype.prod_prod_type]
  simp only [Function.comp, e₂ _ ψ t x hx, Finset.prod_mul_distrib, this, Units.val_mul, Units.coe_prod]; ring

end ArtinSoluble.L.Purity₂.Gen
