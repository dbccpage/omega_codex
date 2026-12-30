import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.CarryCocycle
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import Gln.ArtinConjecture.AllFields.Lifts.Twists.TameSymbol
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {b : Base F} {b' : Base F'} {S T : F.Lev} {S' T' : F'.Lev} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
open BaseChange₃.UnitsAndCharacters DiscreteCohomology EnlargementTwists.Aux
open EnlargementTwists
variable {v w : F.Prime} {g h : F.G}

theorem Δ_spec (d : ¬ Deep v) : ∃ m, Δ v = p ^ m ∧ Nat.card (CommGroup.torsion v.H) = F.q * Δ v ∧ ∀ a, Delta F v.place a ↔ a ≤ m := by
  obtain ⟨z, o, gen, ord, le⟩ := LocalTorusTorsion.gen_prime d
  rw [← Nat.card_zpowers, gen] at ord
  obtain ⟨k, l, q⟩ := (Nat.dvd_prime_pow hp.1).1 (show F.q ∣ p ^ o by rw [← ord, ← orderOf_rootOfUnity d]; exact Subgroup.orderOf_dvd_natCard _ (isOfFinOrder_rt v))
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  have e : Δ v = p ^ m := by simp [Δ, ord, q, pow_add, hp.1.ne_zero]
  refine ⟨m, e, by rw [ord, e, q, pow_add], fun a => ?_⟩
  rw [← add_le_add_iff_left k, le, Delta, q, pow_add, Nat.cast_pow]
  exact ⟨fun h g m => h g ⟨m, g.2⟩, fun h g m => h ⟨g, m.2⟩ m.1⟩

theorem deep_down (l : F' ≤ F) (u : F'.Prime) : Deep (F.prime u.place) ↔ Deep u :=
  DeepPrimeGenerators.deep_prime.trans ⟨fun h => ⟨h.1, fun _ m => h.2 ⟨m.1, l m.2⟩⟩, deep_of⟩

theorem Δ_dvd (l : F' ≤ F) (q : F'.q = F.q) {u : F'.Prime} (m : u.place ∈ S) (d : ¬ Deep u) : Δ (F.prime u.place) ∣ Δ u := by
  have d' := mt (deep_down l u).1 d
  obtain ⟨o, e, h⟩ := LocalTorusTorsion.card_tor' m (mt DeepPrimeGenerators.deep_prime.2 d')
  obtain ⟨o', e', h'⟩ := LocalTorusTorsion.card_tor' (S := S.above l) m d
  have := pow_dvd_pow p ((h' o).2 fun g m => (h o).1 le_rfl g ⟨m.1, l m.2⟩)
  rwa [← e, ← e', LocalTorusTorsion.card_tor m, LocalTorusTorsion.card_tor (S := S.above l) m, F'.prime_place, (Δ_spec d).choose_spec.2.1, (Δ_spec d').choose_spec.2.1, q,
    Nat.mul_dvd_mul_iff_left (one_lt_q F).le] at this

theorem toCl_lc (m : v ∈ S.primes) (d : g ∈ Dec v) : S.toCl g = S.art (S.incl v ((chosenPlaceAbove₃ v).lc g)) := by rw [← Ov.loc_eq]; exact (S.artin_loc (S.mem_primes.1 m) _ d).symm
theorem tors_lc (t : g ∈ Tors v) : IsOfFinOrder ((chosenPlaceAbove₃ v).lc g) := (tor_iff (chosenPlaceAbove₃ v) t.1).1 t.2
theorem tau_tors (s : ¬ Wild v ∧ ¬ Deep v) : tau v ∈ Tors v := ⟨tau_mem s.1, tors_inertia s.1 s.2 (isTau_tau s.1).1.1.1⟩
variable (S v) in
theorem exists_loc : ∃ f : v.H →* S.LevelClassGroup, ∀ g ∈ Dec v, S.toCl g = f ((chosenPlaceAbove₃ v).lc g) :=
  ⟨((Fld.Lev.lower (S.le_add v.place)).comp ((S.add v.place).art.comp ((S.add v.place).incl v))).toMonoidHom, fun g d => by
    rw [← DeepPrimeGenerators.lower_toCl (S.le_add v.place), toCl_lc ((S.add _).mem_primes.2 (S.mem_add_self _)) d]; rfl⟩

theorem tors_toCl (t : g ∈ Tors v) : IsOfFinOrder (S.toCl g) := let ⟨f, h⟩ := exists_loc S v; h g t.1 ▸ f.isOfFinOrder (tors_lc t)

theorem kills {η} (h : η ∈ S.homs R) (w : ¬ Wild v) (z : η (tau v) = 0) (t : g ∈ Tors v) : η g = 0 := by
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl h
  obtain ⟨f, e⟩ := exists_loc S v
  rw [comp_apply, e g t.1]
  by_cases d : Deep v
  · rw [free_deep d _ (tors_lc t), map_one, additiveCharacter_one c]
  obtain ⟨a, k⟩ := Subgroup.mem_zpowers_iff.1 ((torsion_tau (chosenPlaceAbove₃ v) w d (isTau_tau w).1).le (tors_lc t))
  rw [← k, map_zpow, additiveCharacter_zpow c, ← e _ (tau_mem w)]; exact mul_eq_zero_of_right _ z

theorem pure (H : S.Ample) (k : ℕ) {u} (m : u ∈ S.U) (h : ∀ v : S.primes, Wild v.1 ∨ Deep v.1 → ∃ y, IsOfFinOrder (S.proj v u / y ^ p ^ k)) :
    ∃ (c : ℕ) (y : S.H), u * root S ^ c = y ^ p ^ k := by
  induction k generalizing u with
  | zero => exact ⟨0, u, by simp⟩
  | succ k ih =>
  obtain ⟨η, r⟩ : ∃ η : F.G → ZMod p, BaseChange₃.UnitsAndCharacters.Rel chosenPlaceAbove₃ u η := by apply exists_rel; exact m
  have hη := homs_iff_mu.2 r.mem
  have L {w} (m : w ∈ S) (c : ℕ) (y) (e : rt (F.prime w) ^ c = S.proj ⟨_, Univ.prime_mem.2 m⟩ u / y ^ p ^ (k + 1)) (g : F.G) (d : ↑g ∈ w.D) : η g = c * F.σ g := by
    have a := (rec_σ (F.prime w)).pow c
    have := (r.loc ⟨_, Univ.prime_mem.2 m⟩).sub_mem ⟨a.mem, fun χ c => by rw [← a.eq χ c, e, additiveCharacter_div c, additiveCharacter_pow c]; simp⟩
    have V : BaseChange₃.Van (η - c • F.σ) (F.prime w).place := by
      rwa [mu_p, mem_B1_tr] at this
    simpa [sub_eq_zero] using van_of_prime (sub_mem hη (nsmul_mem S.σ_mem c)).1 (F.prime_place _) V g d
  have D (w) (m : w ∈ S) (d : w.IsDeep F.G) (g : F.G) (i : ↑g ∈ w.D) : η g = 0 := by
    obtain ⟨y, o⟩ := h ⟨_, Univ.prime_mem.2 m⟩ (.inr (DeepPrimeGenerators.deep_prime.2 d))
    simpa using L m 0 y ((pow_zero _).trans (free_deep (DeepPrimeGenerators.deep_prime.2 d) _ o).symm) g i
  obtain ⟨c, rfl⟩ : ∃ c : ZMod p, η = c • F.σ := H.cases.elim (fun f1 => H.l η hη D fun w m => by
    have W := (ArtinAllFieldsProofs.YRes2.wild_prime (F := F) w).2 m
    obtain ⟨y, o⟩ := h ⟨_, W.mem S⟩ (.inl W)
    obtain ⟨c, e⟩ := (isOfFinOrder_rt _).mem_powers_iff_mem_zpowers.2 ((torsion_witness (f1 _ W)).le o)
    exact ⟨c, L (S.isLevel.2 m) c y e⟩) fun l => l η hη D
  obtain ⟨a, ma, e⟩ := exists_pow_unit (r := chosenPlaceAbove₃) H.surj (mul_mem m (pow_mem root_mem (-c).val)) (by convert r.mul (rel_root.pow (-c).val); ext; simp [↓Pi.smul_apply, ↓Pi.add_apply])
  obtain ⟨d, y, f⟩ := ih ma fun v s => (h v s).imp fun y o => .of_pow (by
    rw [div_pow, ← map_pow, e, ← pow_mul, map_mul, mul_div_right_comm, map_pow]; exact o.mul (isOfFinOrder_rt _).pow) hp.1.ne_zero
  exact ⟨(-c).val + d * p, y, by rw [pow_add, ← mul_assoc, ← e, pow_mul, ← mul_pow, f, ← pow_mul]; rfl⟩

theorem exists_retr (H : S.Ample) (m : w ∈ S.primes) (s : ¬ Wild w ∧ ¬ Deep w) {k} (δ : Delta F w.place (k + 1)) : ∃ η ∈ S.homs (ZMod (p ^ (k + 1))),
    η (tau w) = 1 ∧ η (frob w) = 0 ∧ ∀ v ≠ w, ∀ g ∈ Dec v, v ∈ S.primes ∧ ¬ Wild v ∧ ¬ Deep v ∨ g ∈ Tors v → η g = 0 := by
  have τ := (isTau_tau s.1).1
  obtain ⟨χ, c, h1, h0⟩ : ∃ χ ∈ Ch w.H (ZMod (p ^ (k + 1))), χ ((chosenPlaceAbove₃ w).lc (tau w)) = 1 ∧ χ ((chosenPlaceAbove₃ w).lc (frob w)) = 0 := by
    obtain ⟨x, hx, e⟩ := exists_ram s.1 s.2 τ δ
    obtain ⟨u, hu, un, f⟩ := exists_unr (p ^ (k + 1)) (isFrob_frob w)
    obtain ⟨χ, c, h⟩ := (chosenPlaceAbove₃ w).exists_additiveCharacter_comp_lc (sub_mem hx (nsmul_mem hu (x (frob w)).val))
    have a := h _ (tau_mem s.1)
    have d := h _ (frob_mem w)
    simp [↓Pi.smul_apply, ↓Pi.sub_apply, e, f, un _ τ.1.1] at a d
    exact ⟨χ, c, a.symm, d.symm⟩
  have pN : (p : ZMod (p ^ (k + 1))) ^ (k + 1) = 0 := mod_cast ZMod.natCast_self _
  have hr : χ (rt w) = 0 := by
    obtain ⟨y, e⟩ := ((reciprocity_rt (p ^ (k + 1)) w).of_eq (k := 0) (delta_iff_reduction_vanishes.1 δ)).mem_B1.1 (zero_mem _)
    simp [← e, additiveCharacter_pow c, pN]
  have same (x) : S.proj ⟨w, m⟩ (S.incl w x) = x := S.proj_incl ⟨w, m⟩ x
  have ne {v x} {u : S.primes} (h : u.1 ≠ v) : S.proj u (S.incl v x) = 1 := S.proj_incl_of_ne h x
  let M : Subgroup S.H := ⨅ (v : S.primes) (_ : Wild v.1 ∨ Deep v.1), (CommGroup.torsion _).comap (S.proj v).toMonoidHom
  have inM {v x} (h : ¬ Wild v ∧ ¬ Deep v ∨ IsOfFinOrder x) : S.incl v x ∈ M := Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun d => by
    change IsOfFinOrder (S.proj u _)
    rcases eq_or_ne u.1 v with rfl | e
    · rw [S.proj_incl]; exact h.resolve_left fun h => d.elim h.1 h.2
    · rw [ne e]; exact .one
  let Z := (M ⊓ (additiveCharacterHom (comp_mem_additiveCharacters c (S.proj ⟨w, m⟩))).ker).map S.art.toMonoidHom ⊔ (powMonoidHom (p ^ (k + 1))).range
  have out : S.toCl (tau w) ^ p ^ k ∉ Z := fun h => by
    obtain ⟨_, ⟨a, ⟨ma, z : χ _ = 0⟩, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Subgroup.mem_sup.1 h
    obtain ⟨y, rfl⟩ := H.surj y
    rw [toCl_lc m (tau_mem s.1)] at e
    obtain ⟨d, x, f⟩ := pure H (k + 1) (u := a / S.incl w ((chosenPlaceAbove₃ w).lc (tau w)) ^ p ^ k * y ^ p ^ (k + 1))
      (show S.art _ = 1 by rw [div_mul_eq_mul_div, map_div, div_eq_one, map_mul, map_pow, map_pow]; exact e) fun v d => ⟨S.proj v y, by
        rw [map_mul, map_pow, mul_div_cancel_right]; exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (M.div_mem ma (pow_mem (inM (.inl s)) _)) v) d⟩
    have C := comp_mem_additiveCharacters c (S.proj ⟨w, m⟩)
    have e₁ := (congrArg χ (same _)).trans h1
    obtain ⟨ψ, c, h1, z, hr⟩ : ∃ ψ ∈ Ch S.H (ZMod (p ^ (k + 1))), ψ (S.incl w ((chosenPlaceAbove₃ w).lc (tau w))) = 1 ∧ ψ a = 0 ∧ ψ (root S) = 0 := ⟨_, C, e₁, z, hr⟩
    have := congrArg ψ f
    simp only [additiveCharacter_mul c, additiveCharacter_div c, additiveCharacter_pow c] at this
    rw [h1, z, hr, ZMod.natCast_self] at this
    exact k.not_succ_le_self ((Nat.pow_dvd_pow_iff_le_right hp.1.one_lt).1 ((ZMod.natCast_eq_zero_iff (p ^ k) (p ^ (k + 1))).1 (by linear_combination -this)))
  have op : IsOpen ((powMonoidHom (p ^ (k + 1)) : S.LevelClassGroup →* _).range : Set S.LevelClassGroup) := IsFiniteZpModule.isOpen_range_pow _ _
  replace out := mt (mem_open_of_chars Z (Subgroup.isOpen_mono le_sup_right op) (n := k + 1) fun y => Subgroup.mem_sup_right ⟨y, rfl⟩) out
  push Not at out
  obtain ⟨ξ, cξ, kill, un⟩ := out
  obtain ⟨i, hi⟩ := IsUnit.exists_left_inv (a := ξ (S.toCl (tau w))) <| by
    obtain ⟨a, e⟩ := ZMod.natCast_zmod_surjective (ξ (S.toCl (tau w)))
    rw [← e, ZMod.isUnit_iff_coprime]
    exact hp.1.coprime_pow_of_not_dvd fun ⟨d, f⟩ => un (by rw [additiveCharacter_pow cξ, ← e, f]; push_cast; linear_combination d * pN)
  refine ⟨_, Submodule.smul_mem _ i (comp_mem_homs cξ), hi, mul_eq_zero_of_right i (kill _ (Subgroup.mem_sup_left
    ⟨_, ⟨inM (.inl s), (congrArg χ (same _)).trans h0⟩, (toCl_lc m (frob_mem w)).symm⟩)), fun v e g d h => mul_eq_zero_of_right i ?_⟩
  by_cases m' : v ∈ S.primes
  · exact kill _ (Subgroup.mem_sup_left ⟨_, ⟨inM (h.imp (·.2) tors_lc), (congrArg χ (ne (u := ⟨w, m⟩) e.symm)).trans (additiveCharacter_one c)⟩, (toCl_lc m' d).symm⟩)
  have t : ¬ Wild v := fun h => m' (h.mem S)
  exact kills (comp_mem_homs cξ) t ((mem_homs.1 (comp_mem_homs cξ)).2.2 _ (mt S.mem_primes.2 m') _ (isTau_tau t).1.1.1) (h.resolve_left fun h => m' h.1)

theorem exists_lift {N : ℕ} [PP p N] (U : S.HasSplitArtinAndInjectiveUnits) {ψ} (hψ : ψ ∈ S.homs (ZMod N)) (h : ∀ v, ∀ g ∈ Tors v, ψ g = 0) : ∃ η ∈ Ch S.LevelClassGroup ℤ_[p], ∀ g, rd N (η (S.toCl g)) = ψ g := by
  have := PP.neZero (p := p) (N := N)
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl hψ
  have loc (v : S.primes) (x : v.1.H) (o : IsOfFinOrder x) : ξ (S.art (S.incl v x)) = 0 := by
    obtain ⟨g, d, rfl⟩ := (chosenPlaceAbove₃ v.1).lc_surj x
    rw [← toCl_lc v.2 d]; exact h v g ⟨d, (tor_iff (chosenPlaceAbove₃ v.1) d).2 o⟩
  have tor (x) (o : IsOfFinOrder x) : ξ x = 0 := by
    obtain ⟨s, hs⟩ := U.split
    rw [← hs x, additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)]
    exact Finset.sum_eq_zero fun v _ => loc v _ (((S.proj v).comp s).toMonoidHom.isOfFinOrder o)
  obtain ⟨n, q, s, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  choose l hl using fun i => ZMod.ringHom_surjective (rd N : ℤ_[p] →+* _) (ξ (s (.ofAdd (Pi.single i 1))))
  let L (x : Multiplicative (Fin n → ℤ_[p])) := x.toAdd ⬝ᵥ l
  have m : L ∈ Ch _ ℤ_[p] := fun x y => add_dotProduct x.toAdd y.toAdd l
  have m' : (fun x => rd N (L x)) ∈ Ch _ (ZMod N) := fun x y => by simp [additiveCharacter_mul m]
  have key (x) : rd N (L x) = ξ (s x) := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom m', IsFiniteZpModule.continuous _⟩)
    (f' := ⟨additiveCharacterHom (comp_mem_additiveCharacters c s), IsFiniteZpModule.continuous _⟩) fun i => (congrArg (rd N) (single_one_dotProduct i l)).trans (hl i)) x
  exact ⟨_, comp_mem_additiveCharacters m q, fun g => (key _).trans (sub_eq_zero.1 ((additiveCharacter_div c _ _).symm.trans (tor _ (by simp [k, e]))))⟩

variable (b) in
def cy (w : F.Prime) (g h : F.G) : ℕ := if Δ w ≤ b.r w g + b.r w h then 1 else 0

theorem r_mul (m : w ∈ b.null) : (b.r w (g * h) : R) = b.r w g + b.r w h - Δ w * cy b w g h := by
  rw [b.r_mul w m, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (b.r_lt m g), Nat.mod_eq_of_lt (b.r_lt m h), cy]; split_ifs with l <;> simp [l]

theorem r_pow (m : w ∈ b.null) {a} (d : Δ w ∣ b.r w g * a) : b.r w (g ^ a) = 0 := by
  have : (b.r w (g ^ a) : ZMod (Δ w)) = a • (b.r w g : ZMod (Δ w)) := congrFun (map_pow b.hom g a) ⟨w, m⟩
  exact Nat.eq_zero_of_dvd_of_lt (by rwa [← ZMod.natCast_eq_zero_iff, this, nsmul_eq_mul', ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]) (b.r_lt m _)

theorem r_tau (r : v ∈ b.ram) (m : w ∈ b.null) : b.r w (tau v) = if v = w then 1 else 0 := by
  split_ifs with e
  exacts [e ▸ (b.r_self w m).1, b.r_other w m v e _ (tau_mem (b.shallow v r).1) (.inl r)]

theorem pow_ker (r : v ∈ b.ram) (d : g ∈ Dec v) : g ^ Δ v ∈ b.hom.ker := b.mem_ker.2 fun w m => r_pow m <| by
  rcases eq_or_ne v w with rfl | e
  exacts [dvd_mul_left .., by simp [b.r_other w m v e g d (.inl r)]]

variable (b b') in
structure Twist (l : F' ≤ F) (w : F.Prime) where
  m : F'.G → ℤ_[p]
  a : F'.Prime → ℕ
  cont : Continuous m
  mul : ∀ g h, m (g * h) + (∑ u ∈ b'.null, a u * cy b' u g h : ℕ) = m g + m h + cy b w (Fld.res l g) (Fld.res l h)
  one : m 1 = 0
  tors : ∀ v ∉ b'.null, ∀ c g, c * g * c⁻¹ ∈ Tors v → m g = 0
  sigma : ∀ v ∈ b'.ram, m (sigma v) = 0

theorem exists_twist (H : Above b S b' S') (m : w ∈ b.null) : ∃ c : Twist b b' H.le w, ∀ g ∈ inertiaOff F'.G S'.set, c.m g = 0 := by
  have : PP p (Δ w) := ⟨hp.1, _, (Δ_spec (b.shallow w (b.null_le m)).2).choose_spec.1⟩
  have := PP.neZero (p := p) (N := Δ w)
  have nz : (Δ w : ℤ_[p]) ≠ 0 := NeZero.ne _
  have off {u : F'.Prime} (e : F.prime u.place ≠ w) {g} (t : g ∈ Tors u) : b.r w (Fld.res H.le g) = 0 := by
    have C (a g) : (b.r w (a * g * a⁻¹) : ZMod (Δ w)) = b.r w g := congrFun (show b.hom (a * g * a⁻¹) = b.hom g by simp) ⟨w, m⟩
    have t := ArtinAllFieldsProofs.YRes2.tors_conj H.le u t
    exact (((ZMod.natCast_eq_natCast_iff ..).1 (C _ _)).eq_of_lt_of_lt (b.r_lt m _) (b.r_lt m _)).symm.trans (b.r_other w m _ e _ t.1 (.inr t))
  let c (u : F'.Prime) := b.r w (Fld.res H.le (tau u))
  have dv (u) (k : u ∈ b'.null) : ∃ a, c u * Δ u = Δ w * a := by
    have s := b'.shallow u (b'.null_le k)
    rcases eq_or_ne (F.prime u.place) w with rfl | e
    exacts [(Δ_dvd H.le H.q (Univ.prime_mem.1 (b.ram_le (b.null_le m))) s.2).mul_left _, ⟨0, by simp [c, off e (tau_tors s)]⟩]
  choose! a ha using dv
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F'.G → ℤ, ∀ g, ψ g = b.r w (Fld.res H.le g) - ∑ u ∈ b'.null, (c u * b'.r u g : ℤ) := ⟨_, fun _ => rfl⟩
  have mul (g h) : ψ (g * h) = ψ g + ψ h + Δ w * ((∑ u ∈ b'.null, a u * cy b' u g h : ℕ) - cy b w (Fld.res H.le g) (Fld.res H.le h)) := by
    have (u) (k : u ∈ b'.null) : (c u * b'.r u (g * h) : ℤ) = c u * b'.r u g + c u * b'.r u h - Δ w * (a u * cy b' u g h) := by
      rw [r_mul k]; linear_combination -cy b' u g h * (mod_cast ha u k : (c u * Δ u : ℤ) = Δ w * a u)
    rw [hψ, hψ, hψ, Finset.sum_congr rfl this, map_mul, r_mul m]; push_cast [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have ct : Continuous ψ := funext hψ ▸ (((b.r_cont w m).comp Nat.cast).continuous.comp (Fld.res H.le).continuous).sub
    (continuous_finset_sum _ fun u k => ((b'.r_cont u k).comp fun x : ℕ => (c u * x : ℤ)).continuous)
  have zero {g} (k : ∀ u ∈ b'.null, b'.r u g = 0) : ψ g = b.r w (Fld.res H.le g) := by simp +contextual [hψ, k]
  have U {g} (i : g ∈ inertiaOff F'.G S'.set) (u k) := b'.r_unr u k g (i.imp fun _ h => ⟨fun m => h.1 (H.lev' m), h.2⟩)
  have T {v} (nv : v ∉ b'.null) {g} (t : g ∈ Tors v) (u k) := b'.r_other u k v (ne_of_mem_of_not_mem k nv).symm g t.1 (.inr t)
  have hom : (fun g => (ψ g : ZMod (Δ w))) ∈ S'.homs _ := mem_homs.2 ⟨fun g h => by simp [mul], continuous_of_discreteTopology.comp ct, fun x o g i => by
    simp [zero (U ⟨x, o, i⟩), b.r_unr w m (Fld.res H.le g) ⟨x, fun m => o (H.subset (H.lev m)), i⟩]⟩
  obtain ⟨η, cη, e⟩ := exists_lift (H.null w.place (by rwa [F.prime_place])).2 hom fun v g t => by
    by_cases k : v ∈ b'.null
    · exact kills hom (b'.shallow v (b'.null_le k)).1 (by simp +contextual [hψ, r_tau (b'.null_le k), k, c]) t
    simp [zero (T k t), off (fun e => k (F'.prime_place v ▸ (H.null _ (e.symm ▸ m)).1)) t]
  choose μ hμ using fun g => rd_eq_zero_iff_dvd.1 (show rd (Δ w) (η (S'.toCl g) - ψ g) = 0 by simp [e])
  have Z {g} (o : IsOfFinOrder (S'.toCl g)) (k : ∀ u ∈ b'.null, b'.r u g = 0) : μ g = 0 := by
    obtain ⟨d, pos, o⟩ := o.exists_pow_eq_one
    have z : η (S'.toCl g) = 0 := by simpa [additiveCharacter_pow cη, additiveCharacter_one cη, pos.ne'] using congrArg η o
    have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).1 (by simpa [z, zero k] using (e g).symm)) (b.r_lt m (Fld.res H.le g))
    exact mul_left_cancel₀ nz (by rw [← hμ]; simp [z, zero k, this])
  have one : ∀ u ∈ b'.null, b'.r u 1 = 0 := b'.mem_ker.1 (one_mem _)
  refine ⟨⟨μ, a, ?_, fun g h => mul_left_cancel₀ nz ?_, Z (by simp) one, fun v k c g t =>
    Z (by simpa using tors_toCl (S := S') t) (b'.mem_ker.1 (by simpa using b'.mem_ker.2 (T k t))), fun v r =>
    Z (by rw [sigma, map_pow]; exact (tors_toCl (tau_tors (b'.shallow v r))).pow) (b'.mem_ker.1 (pow_ker r (tau_mem (b'.shallow v r).1)))⟩, fun g i => Z ?_ (U i)⟩
  · exact ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ nz)).continuous_iff.2
      ((((continuous_of_mem_Ch cη).comp S'.toCl.continuous).sub ((continuous_of_discreteTopology (f := Int.cast)).comp ct)).congr hμ)
  · simp only [mul_add, ← hμ, mul, map_mul, additiveCharacter_mul cη]; push_cast; ring
  obtain ⟨x, o, i⟩ := i
  rw [eq_one_of_chars (p := p) (x := S'.toCl g) fun _ χ c => (mem_homs.1 (comp_mem_homs c)).2.2 x o g i]; exact .one

end ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction
