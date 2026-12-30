import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.CornerReciprocity
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.PairExistence
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false
open Function
variable {x : S.Λ →+* R} {ℓ : F.G →* R} {b c e : F.G → R}

theorem surj_up (s : Surjective S.art) (le : S ≤ T) : Surjective T.art := UnitsAndCharacters.art_surjective_iff_homs_eq_zero.2 fun η m v =>
  UnitsAndCharacters.art_surjective_iff_homs_eq_zero.1 s η (mem_homs_of_van m fun w h _ => v w h) fun w h => v w (le h)

theorem chi_clKer (x : S.Λ →+* R) {g} (h : g ∈ clKer F.G S.set) : chi x g = 1 ∧ inv (chi x) g = 1 := by
  simp [inv_apply, chi_apply, toCl_eq_one.2 h]
theorem comm_mem (S : F.Lev) (g h : F.G) : g * h * g⁻¹ * h⁻¹ ∈ clKer F.G S.set := toCl_eq_one.1 (by simp)

def Fam.zeros {a} (f : Fam S A Z ℓ b a) : Subgroup F.G where
  carrier := {g | b g = 0}
  one_mem' := f.one
  mul_mem' {g h} (x : b g = 0) (y : b h = 0) := by simp [f.mul, x, y]
  inv_mem' {g} (x : b g = 0) := by simpa [f.one, x] using (f.mul g⁻¹ g).symm

theorem Fam.ram {a} (f : Fam S A Z ℓ b a) {g : F.G} (h : ↑g ∈ ramKer F.G S.set) : b g = 0 :=
  mem_of_mem_ramKer S.isLevel.stable (H := f.zeros) f.cont.isClosed_zero f.unr h
theorem toCl_ram {g : F.G} (h : ↑g ∈ ramKer F.G S.set) : S.toCl g = 1 := (cl_coe g).symm.trans (cl_eq_one_of_mem_ramKer h)

theorem exists_marks {q : Marked p} (h : IsNew S q) : ∃ (w : Place p) (τ φ : F.G), q = ⟨w, τ, φ⟩ := ⟨q.w, ⟨_, h.deep.isTau.1.2⟩, ⟨_, h.deep.isFrob.mem⟩, rfl⟩

namespace Triple
variable (t : Triple S A (chi x) b c e) {h u v : F.G}
include t

theorem eq_zero_and_eq_zero_of_mem_comm (hh : h ∈ comm₂ S) : b h = 0 ∧ c h = 0 :=
  let ⟨_, hb⟩ := t.fst; let ⟨_, hc⟩ := t.snd
  Subgroup.commutator_le (H₃ := hb.zeros ⊓ hc.zeros) |>.2 (fun u hu v hv => ⟨(hb.comm u v).trans (by simp [chi_clKer x hu, chi_clKer x hv]),
    (hc.comm u v).trans (by simp [chi_clKer x hu, chi_clKer x hv])⟩) hh
theorem add (g) (z : c h = 0) : e (g * h) = e g + e h := by simp [t.mul, z]
theorem one : e 1 = 0 := by simpa using t.add 1 t.snd.choose_spec.one
theorem neg (z : c h = 0) : e h⁻¹ = -e h := eq_neg_of_add_eq_zero_left (by rw [← t.add _ z, inv_mul_cancel, t.one])
theorem ram (k : ↑h ∈ ramKer F.G S.set) : e h = 0 :=
  let ⟨_, hc⟩ := t.snd
  (mem_of_mem_ramKer S.isLevel.stable (H := ⟨⟨⟨{g | c g = 0 ∧ e g = 0}, fun x y => ⟨hc.zeros.mul_mem x.1 y.1, by rw [t.add _ y.1, x.2, y.2, add_zero]⟩⟩,
    hc.one, t.one⟩, fun x => ⟨hc.zeros.inv_mem x.1, by rw [t.neg x.1, x.2, neg_zero]⟩⟩) (hc.cont.isClosed_zero.inter t.cont.isClosed_zero)
    (fun g m => ⟨hc.unr g m, t.unr g m⟩) k).2
theorem comm (hu : u ∈ clKer F.G S.set) (hv : v ∈ clKer F.G S.set) : e (u * v * u⁻¹ * v⁻¹) = b v * c u - b u * c v := by
  have := t.mul (u * v * u⁻¹ * v⁻¹) (v * u)
  rw [show u * v * u⁻¹ * v⁻¹ * (v * u) = u * v by group, t.mul u v, t.mul v u, (chi_clKer x hu).2, (chi_clKer x hv).2,
    (t.eq_zero_and_eq_zero_of_mem_comm (h := u * v * u⁻¹ * v⁻¹) (Subgroup.commutator_mem_commutator hu hv)).1] at this
  linear_combination -this
end Triple

theorem exists_comm (x : S.Λ →+* R) (y) {u v} (hu : u ∈ clKer F.G S.set) (hv : v ∈ clKer F.G S.set) :
    ∃ h ∈ comm₂ S, ∀ {b c e}, Triple S A (chi x) b c e → e h = chi x y⁻¹ * (b v * c u) - chi x y * (b u * c v) :=
  have m := Subgroup.Normal.conj_mem inferInstance u hu y
  ⟨_, Subgroup.commutator_mem_commutator m hv, fun t => (t.comm m hv).trans (by
    rw [t.fst.choose_spec.conj, t.snd.choose_spec.conj, (chi_clKer x hu).1, (chi_clKer x hu).2, inv_apply]; ring)⟩

theorem Triple.scale (t : Triple S A (chi x) b c e) (y) {h} (hh : h ∈ comm₂ S) : ∃ h' ∈ comm₂ S, e h' = (chi x y + chi x y⁻¹) * e h := by
  refine Subgroup.closure_induction (p := fun h _ => ∃ h' ∈ comm₂ S, e h' = (chi x y + chi x y⁻¹) * e h) ?_ ⟨1, one_mem _, by simp [t.one]⟩ ?_ ?_ hh
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨k, m, e1⟩ := exists_comm (A := A) x y hu hv
    obtain ⟨k', m', e2⟩ := exists_comm (A := A) x y⁻¹ hu hv
    exact ⟨_, mul_mem m m', by rw [t.add _ (t.eq_zero_and_eq_zero_of_mem_comm m').2, e1 t, e2 t, commutatorElement_def, t.comm hu hv, inv_inv]; ring⟩
  · rintro u v - hv ⟨k, m, e1⟩ ⟨k', m', e2⟩
    exact ⟨_, mul_mem m m', by rw [t.add _ (t.eq_zero_and_eq_zero_of_mem_comm m').2, t.add _ (t.eq_zero_and_eq_zero_of_mem_comm hv).2, e1, e2, mul_add]⟩
  · rintro u hu ⟨k, m, e1⟩
    exact ⟨_, inv_mem m, by rw [t.neg (t.eq_zero_and_eq_zero_of_mem_comm m).2, t.neg (t.eq_zero_and_eq_zero_of_mem_comm hu).2, e1, mul_neg]⟩

theorem unit_add_one (x : S.Λ →+* R) (y) : IsUnit (chi x y + 1) := by
  have : IsUnit (of ℤ_[p] (S.toCl y) + 1) := by
    rw [isUnit_iff, map_add, aug_of, map_one, one_add_one_eq_two, PadicInt.isUnit_iff]
    exact (PadicInt.norm_natCast_eq_one_iff (n := 2)).2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 F.odd)
  simpa [chi_apply] using this.map x

theorem exists_prod (f : Free (chi x) w) {u v} (hu : u ∈ clKer F.G S.set) (hv : v ∈ clKer F.G S.set) :
    ∃ h ∈ comm₂ S, ∃ h' ∈ comm₂ S, ∃ r r', ∀ {b c e}, Triple S A (chi x) b c e → b u * c v = r * e h + r' * e h' := by
  obtain ⟨y, -, k⟩ := f
  obtain ⟨r, hr⟩ := (k.mul (unit_add_one x y)).exists_right_inv
  obtain ⟨h, m, e1⟩ := exists_comm (A := A) x 1 hu hv
  obtain ⟨h', m', e2⟩ := exists_comm (A := A) x y hu hv
  exact ⟨h, m, h', m', r, -r * chi x y, fun {b c e} t => by
    rw [e1 t, e2 t, inv_one, map_one]; linear_combination -b u * c v * hr + r * b v * c u * chi_inv x y⟩

variable (S ℓ b c e) in
def Val (η : F.G → ZMod p) (r : R) : Prop := ∃ θ, IsTheta S ℓ b c e θ ∧ ∃ a ∈ S.U, S.kummerClass a = η ∧ θ a = r

theorem IsTheta.tame {θ} (h : IsTheta T ℓ b c e θ) (hw : w ∈ T) (n : w ∉ S) : ∃ s, ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * s - s ∧ θ (T.loc w g) = e g - s * c g := by
  obtain ⟨u, ⟨s, ⟨-, t, rfl⟩ | ⟨m, -⟩⟩, k⟩ := h.loc w hw
  exacts [⟨s, fun g hg => ⟨t g hg, k g hg⟩⟩, (n (P_le S m)).elim]

variable [CharP R p]

theorem Val.up {η r} (h : Val S ℓ b c e η r) (t : Triple S A ℓ b c e) (s : Surjective S.art) (le : S ≤ T) (f : ∀ w ∈ T, Free ℓ w) : Val T ℓ b c e η r := by
  obtain ⟨θ₀, H₀, a, ha, rfl, rfl⟩ := h
  obtain ⟨θ, H⟩ := (t.raise le f).exists_theta
  obtain rfl : θ₀ = fun a => θ (S.mapH T le_rfl a) := H₀.unique (H.pull (S' := S) le_rfl le (.id R)) t.free
  obtain ⟨a, ha', rfl, k, I⟩ := UnitsAndCharacters.exists_unit_level s (surj_up s le) le ha
  refine ⟨θ, H, a, ha', k, (UnitsAndCharacters.additiveCharacter_eq_sum_incl_proj H.ch _).trans ((Finset.sum_congr rfl fun v _ => ?_).trans (UnitsAndCharacters.additiveCharacter_eq_sum_incl_proj H.ch _).symm)⟩
  by_cases m : v.1.place ∈ S
  · rw [UnitsAndCharacters.proj_mapH v (S.mem_primes.2 m), UnitsAndCharacters.proj_mapH (T := S) ⟨v, S.mem_primes.2 m⟩ v.2]
  obtain ⟨τ, hτ, k⟩ := I v m
  rw [UnitsAndCharacters.proj_mapH_of_notMem v m, map_one, ← UnitsAndCharacters.part_single, k]
  by_cases g : τ ∈ v.1.D
  swap; rw [T.loc_of_not_mem_D g]
  obtain ⟨z, hz⟩ := H.tame (T.mem_primes.1 v.2) m
  rw [(hz ⟨τ, g.2⟩ g.1).2, t.unr _ ⟨_, m, hτ⟩, t.snd.choose_spec.unr _ ⟨_, m, hτ⟩, UnitsAndCharacters.additiveCharacter_one H.ch]; ring

theorem Triple.val_pair (t : Triple S A (chi x) b c e) (s : Surjective S.art) (le : S ≤ T) (f : ∀ w ∈ T, Free (chi x) w) [IsLocalRing R] {h η}
    (P : PairIn S T h η) : Val T (chi x) b c e (bar η) (-e h) := by
  obtain ⟨q, q', P, m, m'⟩ := P
  obtain ⟨w, τ, φ, rfl⟩ := exists_marks P.fst
  obtain ⟨w', τ', φ', rfl⟩ := exists_marks P.snd
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  let V := (S.add w).add w'
  have l : S ≤ V := (S.le_add _).trans (Lev.le_add _ _)
  have l' : V ≤ T := add_le (add_le le m) m'
  have tV := t.raise l fun w h => f w (l' h)
  have sV := surj_up s l
  obtain ⟨θ, H⟩ := tV.exists_theta
  obtain ⟨a, ha, k⟩ := UnitsAndCharacters.kummerClass_surjective sV (dir_hom P.hom).mem
  refine Val.up ⟨θ, H, a, ha, k, ?_⟩ tV sV l' f
  have ev {U w} {τ φ : F.G} (n : IsNew (F := F) U ⟨w, τ, φ⟩) (i : w ∈ V) (o : w ∉ S) : ∃ z, b φ = chi x φ * z - z ∧
      θ (V.part {⟨_, V.prime_mem_primes.2 i⟩} a) = (e φ - z * c φ) * fp R (bar η τ) := (H.tame i o).imp fun z hz => ⟨(hz φ n.deep.isFrob.mem_D).1, by
    rw [← k]
    exact theta_deep t.p_mem H.ch (t.cont.sub ((IsCont.const z).mul hc.cont)) (fun g h => (hz g h).2) sV ha _ rfl n
      (by simp [t.unr τ ⟨w, o, n.deep.isTau.1.1⟩, hc.unr τ ⟨w, o, n.deep.isTau.1.1⟩])⟩
  have i : w ∈ V := .inl (S.mem_add_self w)
  have i' : w' ∈ V := Lev.mem_add_self _ _
  obtain ⟨z, b1, e1⟩ := ev P.fst i P.fst.notMem
  obtain ⟨z', b2, e2⟩ := ev P.snd i' fun h => P.snd.notMem (.inl h)
  rw [← sum_part H.ch, Fintype.sum_eq_add (⟨_, V.prime_mem_primes.2 i⟩ : V.primes) ⟨_, V.prime_mem_primes.2 i'⟩, e1, e2]
  · obtain ⟨r, hr, rfl⟩ : ∃ r : F.G, ↑r ∈ ramKer F.G S.set ∧ φ * h * r = φ' := ⟨(φ * h)⁻¹ * φ', P.frob, mul_inv_cancel_left _ _⟩
    have u : IsUnit (x _) := notMem_maximalIdeal.1 ((collides_frob P.fst.notMem P.fst.deep.isFrob).not.1 (free_iff.1 (f w m)))
    rw [map_sub, map_one, ← chi_apply] at u
    simp only [hb.mul, hb.ram hr, t.eq_zero_and_eq_zero_of_mem_comm P.mem, map_mul, chi_clKer x (comm₂_le P.mem), chi_clKer x (toCl_eq_one.1 (toCl_ram hr))] at b2
    obtain rfl : z = z' := u.mul_left_cancel (by linear_combination b2 - b1)
    simp only [t.mul, hc.mul, hc.ram hr, t.ram hr, t.eq_zero_and_eq_zero_of_mem_comm P.mem, bar, P.tau τ rfl, P.tau' τ' rfl, map_neg, map_one]; ring
  · exact fun k => P.snd.notMem ((Lev.prime_mem_primes _).1 (Subtype.mk.inj k ▸ (Lev.prime_mem_primes _).2 (S.mem_add_self w)))
  rintro ⟨v, hv⟩ n
  have : v ∈ S.primes := by
    simp only [Ne, Subtype.mk.injEq] at n
    simpa [V, Lev.primes_add, n] using hv
  obtain ⟨y, hy⟩ := (UnitsAndCharacters.van_kummerClass_iff_exists_pow_eq sV ha ⟨v, hv⟩).1 fun g hg => by rw [k, bar, P.van _ (S.mem_primes.1 this) g hg, map_zero]
  rw [UnitsAndCharacters.part_single, ← hy, map_pow, UnitsAndCharacters.additiveCharacter_pow H.ch]; simp

section
variable {ι : Type} [Fintype ι] {f : ι → F.G → ℤ_[p]} {r y : ι → R} (hf : ∀ i, IsDir S (f i))
include hf

theorem Triple.kills (t : Triple S A ℓ b c e) (eq : chi x = ℓ) (o : Over A x) (s : Surjective S.art) (Q : Square S) (hy : ∀ i, Val S ℓ b c e (bar (f i)) (y i))
    (h : ∀ v, Q.D.map x *ᵥ v = 0 → ∃ v', Q.D.map x *ᵥ v' + Q.D.map (derivationCombination x f r) *ᵥ v = 0) : ∑ i, r i * y i = 0 := by
  subst eq
  obtain ⟨θ, H⟩ := t.exists_theta
  choose θ' H' a ha k e' using hy
  simp only [← e', (H' _).unique H t.free]
  obtain ⟨v, z, hv, eb⟩ := (Q.M.spec o).2 b _ t.fst.choose_spec
  obtain ⟨v', hv'⟩ := h v hv
  obtain ⟨b', L⟩ := Q.M.lift hf r o hv hv' z
  obtain rfl : b = _ := funext eb
  exact t.reciprocity H s hf ha k (fun w hw g hg => by simp only [((Q.M.spec o).1 v hv).1.eq w hw g hg, id]; ring) L

theorem Square.lifts (Q : Square S) (hx : x S.zeta = 0) {i j} (u : IsUnit (x (Q.D.adjugate i j))) (h : derivationCombination x f r S.zeta = 0) (v) (hv : Q.D.map x *ᵥ v = 0) :
    ∃ v', Q.D.map x *ᵥ v' + Q.D.map (derivationCombination x f r) *ᵥ v = 0 := by
  obtain ⟨z, rfl⟩ := adj_span (Q.det_eq hx) u hv
  exact lift_adj hf r x ((Q.derivationCombination_eq hx hf r).2 h) j z
end

variable [IsLocalRing R]

theorem Triple.prop (t : Triple S A ℓ b c e) (eq : chi x = ℓ) (o : Over A x) (s : Surjective S.art) (hx : x S.zeta = 0) (h : IsSimple S (Pt.centre x))
    {f₀ r₀} (d₀ : IsDir S f₀) (v₀ : Val S ℓ b c e (bar f₀) r₀) (u₀ : IsUnit r₀) :
    ∃ u, IsUnit u ∧ ∀ f r, IsDir S f → Val S ℓ b c e (bar f) r → dv x f S.zeta = u * r := by
  obtain ⟨Q⟩ := nonempty_square S
  obtain ⟨i, j, u⟩ := (Q.simple_iff h.1).1 h
  replace u : IsUnit (x _) := notMem_maximalIdeal.1 u
  obtain ⟨z, hz⟩ := u₀.dvd (a := dv x f₀ S.zeta)
  refine ⟨z, by_contra fun n => ?_, fun f r d v => u₀.mul_left_cancel ?_⟩
  · obtain ⟨Ω, _, _, _, π, hπ⟩ := exists_residue (p := p) A R
    obtain ⟨θ, H, a, ha, k, e'⟩ := v₀
    have := Triple.kills (S := S) (r := 1) (y := fun _ => π r₀) (fun _ : Unit => d₀) (t.pull le_rfl π t.free) (by rw [← eq]; rfl) (o.map π) s Q
      (fun _ => ⟨_, H.pull (S' := S) le_rfl le_rfl π.toRingHom, a, ha, k, by rw [S.levelNormHom_self]; exact congrArg π e'⟩)
      (Q.lifts (fun _ => d₀) (by simp [hx]) (by exact u.map π) (by simp only [derivationCombination, ← map_pointDerivative x d₀.fn, hz]; simp [(hπ z).2 n]))
    exact (hπ _).1 (by simpa using this) u₀
  have D : ∀ i, IsDir S (![f, f₀] i) := Fin.forall_fin_two.2 ⟨d, d₀⟩
  have := t.kills (r := ![-dv x f₀ S.zeta, dv x f S.zeta]) (y := ![r, r₀]) D eq o s Q (Fin.forall_fin_two.2 ⟨v, v₀⟩) (Q.lifts D hx u (by simp [derivationCombination, mul_comm]))
  simp [hz] at this
  linear_combination this

theorem zeta_down (hx : x S.zeta = 0) (le : S ≤ T) : x.comp (down le) T.zeta = 0 := by
  obtain ⟨u, hu, -⟩ := exists_euler le; simp [hu, hx]
theorem euler_exists_unit_dv_comp_down_zeta (hx : x S.zeta = 0) (le : S ≤ T) (sp : Spares S T (Pt.centre x)) :
    ∃ m, IsUnit m ∧ ∀ f, IsDir S f → dv (x.comp (down le)) f T.zeta = m * dv x f S.zeta :=
  let ⟨z, u, h⟩ := sp.euler inferInstance le
  ⟨x z, notMem_maximalIdeal.1 u, fun f d => by rw [dv_comp_down x le d.fn, h, d.mul, hx]; ring⟩
theorem free_up (h : S.IsZero (Pt.centre x)) (sp : Spares S T (Pt.centre x)) (w) (hw : w ∈ T) : Free (chi x) w :=
  free_iff.2 ((em _).elim (h.free w) (sp w hw))

theorem Triple.exists_val (t : Triple S A (chi x) b c e) (s : Surjective S.art) (h : S.IsZero (Pt.centre x)) {k} (hk : k ∈ comm₂ S) (uk : IsUnit (e k)) :
    ∃ U ≥ S, Spares S U (Pt.centre x) ∧ ∃ f r, IsDir U f ∧ IsUnit r ∧ Val U (chi x) b c e (bar f) r := by
  obtain ⟨g, -, ug⟩ := t.free _ (strict_ne S).some_mem.1
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  obtain ⟨z, hz⟩ := ug.dvd (a := b g)
  have prime {k} (hk : k ∈ comm₂ S) : ∃ (w : Place p) (φ : F.G), ↑φ ∈ w.D ∧ S.toCl φ = S.toCl g ∧ (∀ v ∈ w.prime F.G, ¬ S.Collides (Pt.centre x) v) ∧
      ∀ {U : F.Lev} {θ}, w ∈ U → IsTheta U (chi x) b c e θ → θ (U.loc w φ) = e g - z * c g + e k := by
    obtain ⟨⟨w, τ, φ⟩, a, -, -, o, fr, -⟩ := chebotarev S.isLevel.toIsPrimeSet (g * k).2 Set.countable_empty
    lift φ to F.G using a.isFrob.mem
    obtain ⟨r, hr, rfl⟩ : ∃ r : F.G, ↑r ∈ ramKer F.G S.set ∧ g * k * r = φ := ⟨(g * k)⁻¹ * φ, fr, mul_inv_cancel_left _ _⟩
    have cl : S.toCl (g * k * r) = S.toCl g := by simp [toCl_ram hr, toCl_eq_one.2 (comm₂_le hk)]
    have ch : chi x (g * k * r) = chi x g := by rw [chi_apply, cl, chi_apply]
    have d : ↑(g * k * r) ∈ w.D := a.isFrob.mem_D
    refine ⟨w, _, d, cl, fun v ⟨y, hy, e⟩ c => free_iff.1 ⟨_, d, ch ▸ ug⟩ (collides_smul hy (e ▸ c)), fun i H => ?_⟩
    obtain ⟨z', k⟩ := H.tame (S := S) i fun m => o 1 (by simpa using m)
    obtain ⟨k1, k2⟩ := k _ d
    simp only [ch, hb.mul, hb.ram hr, t.eq_zero_and_eq_zero_of_mem_comm hk] at k1
    obtain rfl : z = z' := ug.mul_left_cancel (by linear_combination k1 - hz)
    simp only [k2, t.mul, hc.mul, hc.ram hr, t.ram hr, t.eq_zero_and_eq_zero_of_mem_comm hk]; ring
  obtain ⟨w, φ, d, cl, n, ev⟩ := prime hk
  obtain ⟨w', φ', d', cl', n', ev'⟩ := prime (one_mem _)
  obtain ⟨U, le, i, i', sp⟩ : ∃ U ≥ S, w ∈ U ∧ w' ∈ U ∧ Spares S U (Pt.centre x) := ⟨(S.add w).add w', (S.le_add _).trans (Lev.le_add _ _),
    .inl (S.mem_add_self w), Lev.mem_add_self _ _, fun v m o => Or.elim m (fun m => n v (Or.resolve_left m o)) (n' v)⟩
  obtain ⟨θ, H⟩ := (t.raise le (free_up h sp)).exists_theta
  replace s := surj_up s le
  suffices ∃ a ∈ U.U, IsUnit (θ a) from
    let ⟨a, ha, u⟩ := this; ⟨U, le, sp, _, _, dir_up (UnitsAndCharacters.isKummer_kummerClass s ha).1, u, θ, H, a, ha, (bar_up _).symm, rfl⟩
  by_contra! nu
  obtain ⟨Ω, _, _, _, π, hπ⟩ := exists_residue (p := p) A R
  refine (hπ _).1 (eq_of_forms (p := p) (by simp) fun l => ?_) uk
  obtain ⟨κ, ch, hκ⟩ : ∃ κ ∈ UnitsAndCharacters.Ch U.LevelClassGroup (ZMod p), ∀ a, κ (U.art a) = l (π (θ a)) :=
    ⟨_, UnitsAndCharacters.toAdd_hom_mem_Ch (U.art.toMonoidHom.liftOfSurjective s ⟨UnitsAndCharacters.additiveCharacterHom (χ := fun a => l (π (θ a))) fun a b => by simp [UnitsAndCharacters.additiveCharacter_mul H.ch],
      fun a ha => (congrArg l ((hπ _).2 (nu a ha))).trans l.map_zero⟩), fun a => congrArg Multiplicative.toAdd (U.art.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ a)⟩
  obtain ⟨m1, m2, m3⟩ := U.mem_homs_zmod.1 (UnitsAndCharacters.comp_mem_homs ch)
  obtain ⟨κ', -, e'⟩ := UnitsAndCharacters.exists_additiveCharacter_comp_toCl (S.mem_homs_zmod.2 ⟨m1, m2, fun v o y j => (em' (v ∈ U)).elim (m3 v · y j) fun i => by
    obtain ⟨z, k⟩ := H.tame i o
    rw [comp_apply, ← U.artin_loc i y (v.I_le_D j), hκ, (k y (v.I_le_D j)).2, t.unr y ⟨v, o, j⟩, hc.unr y ⟨v, o, j⟩]; simp⟩)
  have : (κ ∘ U.toCl) φ = (κ ∘ U.toCl) φ' := by rw [e']; exact congrArg κ' (cl.trans cl'.symm)
  rw [comp_apply, comp_apply, ← U.artin_loc i φ d, ← U.artin_loc i' φ' d', hκ, hκ, ev i H, ev' i' H, t.one] at this
  simpa using this

set_option maxHeartbeats 600000 in
theorem Triple.exists_unit (t : Triple S A (chi x) b c e) (pb : Prim b) (pc : Prim c) (o : Over A x) (s : Surjective S.art) (hx : x S.zeta = 0)
    (h : IsSimple S (Pt.centre x)) : (∃ k ∈ comm₂ S, IsUnit (e k)) ∧ ∃ u, IsUnit u ∧
      ∀ T (le : S ≤ T), Spares S T (Pt.centre x) → ∃ m, IsUnit m ∧ (∀ f, IsDir S f → dv (x.comp (down le)) f T.zeta = m * dv x f S.zeta) ∧
        ∀ f r, IsDir T f → Val T (chi x) b c e (bar f) r → dv (x.comp (down le)) f T.zeta = m * (u * r) := by
  obtain ⟨k, hk, uk⟩ : ∃ k ∈ comm₂ S, IsUnit (e k) := by
    obtain ⟨g, g', u⟩ := pb
    obtain ⟨y, y', v⟩ := pc
    obtain ⟨k, m, k', m', r, r', E⟩ := exists_prod (A := A) (t.free _ (strict_ne S).some_mem.1) (comm_mem S g g') (comm_mem S y y')
    obtain a | a := isUnit_or_isUnit_of_isUnit_add (E t ▸ u.mul v)
    exacts [⟨k, m, isUnit_of_mul_isUnit_right a⟩, ⟨k', m', isUnit_of_mul_isUnit_right a⟩]
  obtain ⟨U, lU, spU, f₀, r₀, d₀, ur, w₀⟩ := t.exists_val s h.1 hk uk
  have v₀ {V} (l : U ≤ V) (sp : Spares S V (Pt.centre x)) := w₀.up (t.raise lU (free_up h.1 spU)) (surj_up s lU) l (free_up h.1 sp)
  have key {V} (l : U ≤ V) (sp : Spares S V (Pt.centre x)) := (t.raise (lU.trans l) (free_up h.1 sp)).prop (chi_down x (lU.trans l)) (o.down _)
    (surj_up s (lU.trans l)) (zeta_down hx _) (h.up (lU.trans l) sp) (d₀.mono l) (v₀ l sp) ur
  obtain ⟨m₀, i₀, h₀⟩ := euler_exists_unit_dv_comp_down_zeta hx lU spU
  obtain ⟨u₀, uu, k₀⟩ := key le_rfl spU
  obtain ⟨u, rfl⟩ := i₀.dvd (a := u₀)
  refine ⟨⟨k, hk, uk⟩, u, isUnit_of_mul_isUnit_right uu, fun T le sp => ?_⟩
  obtain ⟨V, l1, l2, spV⟩ : ∃ V, T ≤ V ∧ U ≤ V ∧ Spares S V (Pt.centre x) :=
    ⟨⟨_, T.isLevel.union U.isLevel.toIsPrimeSet⟩, fun _ => .inl, fun _ => .inr, fun w m => Or.elim m (sp w) (spU w)⟩
  obtain ⟨m₁, i₁, h₁⟩ := euler_exists_unit_dv_comp_down_zeta (zeta_down hx le) l1 (spV.up le)
  obtain ⟨m₂, i₂, h₂⟩ := euler_exists_unit_dv_comp_down_zeta (zeta_down hx lU) l2 (spV.up lU)
  rw [RingHom.comp_assoc, down_down] at h₁ h₂
  obtain ⟨m, rfl⟩ := i₁.dvd (a := m₂)
  obtain ⟨v, -, kV⟩ := key l2 spV
  have E0 := kV _ _ (d₀.mono l2) (v₀ l2 spV)
  rw [h₂ _ d₀, k₀ _ _ d₀ (v₀ le_rfl spU), ← mul_assoc] at E0
  refine ⟨_, (isUnit_of_mul_isUnit_right i₂).mul i₀, fun f d => i₁.mul_left_cancel ?_, fun f r d w => i₁.mul_left_cancel ?_⟩
  · rw [← h₁ f (d.mono le), h₂ f (d.mono lU), h₀ f d]; ring
  · rw [← h₁ f d, kV f r (d.mono l1) (w.up (t.raise le (free_up h.1 sp)) (surj_up s le) l1 (free_up h.1 spV)), ← ur.mul_right_cancel E0]; ring

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
