import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalReciprocity
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Selmer.AuxiliaryPrime
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {N M : ℕ} [hN : PP p N] [PP p M] {S T : F.Lev}
  {A : Type} [CommRing A] {w w' : Place p} {h k : F.G → ZMod N} {a b : S.H}

theorem complex (F : Fld E) : TotallyComplex F.G := E.complex.mono F.le

theorem Ov.mem_lev {v : S.primes} (o : Ov v.1) : o.w ∈ S := S.prime_mem_primes.1 (o.eq.symm ▸ v.2)

theorem isReps (S : F.Lev) (r : ∀ v : F.Prime, Ov v) : IsReps F.G S.set fun v : S.primes => (r v).w :=
  ⟨fun v => (r v).mem_lev, fun w hw => ⟨⟨_, S.prime_mem_primes.2 hw⟩, F.prime_eq_iff.1 (r _).eq.symm⟩,
    fun i j g hg e => Subtype.ext ((r i).eq.symm.trans ((F.prime_eq_iff.2 ⟨g, hg, e⟩).symm.trans (r j).eq))⟩

theorem homs_iff : h ∈ S.homs (ZMod N) ↔ h ∈ Z1S (tr F N) S.set := by
  rw [S.mem_homs_iff_continuous (isFiniteZpModule_zmod N)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨mem_Z1_of_continuous_of_cocycle (b.comp (by fun_prop)) fun x y _ _ => a x y, c⟩,
    fun a => ⟨fun x y => a.1.2 x y trivial trivial, (Aux.AuxiliaryPrimeExistence₃.locConst a.1.1).continuous, a.2⟩⟩

theorem homs_iff_mu {η : F.G → ZMod p} : η ∈ S.homs (ZMod p) ↔ η ∈ Z1S (mu F p) S.set := by rw [mu_p, homs_iff]

theorem comp_mem_homs {ξ : S.LevelClassGroup → A} (c : ξ ∈ Ch S.LevelClassGroup A) : ξ ∘ S.toCl ∈ S.homs A := S.mem_homs_iff.2 ⟨additiveCharacterHom c, fun _ => rfl⟩

theorem exists_additiveCharacter_comp_toCl {η : F.G → A} (m : η ∈ S.homs A) : ∃ ξ ∈ Ch S.LevelClassGroup A, η = ξ ∘ S.toCl :=
  let ⟨f, e⟩ := S.mem_homs_iff.1 m; ⟨_, toAdd_hom_mem_Ch f, funext e⟩

theorem van_of_prime {η : F.G → A} (c : η ∈ Ch F.G A) (e : F.prime w = F.prime w') (z : Van η w) : Van η w' := fun x hx => by
  obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e.symm
  rw [← additiveCharacter_conj c ⟨g, hg⟩]; exact z _ (Place.mem_D_smul.1 hx)

theorem ε_of_I (hw : w ∉ S) {g : F.G} (hg : ↑g ∈ w.I) : F.ε g = 1 :=
  Place.eps_eq_one_of_mem_I (fun e => hw (S.isLevel.pPlaces_subset e)) hg

theorem muCocycle_apply_mul (hh : h ∈ Z1 (mu F N) ⊤) (x y : F.G) : h (x * y) = h x + rd N (F.ε x : ℤ_[p]) * h y := by
  rw [hh.2 x y trivial trivial, mu_apply]

theorem lower (hh : h ∈ Z1S (mu F N) T.set) (u : ∀ w ∈ T, w ∉ S → ∃ w', F.prime w = F.prime w' ∧ Unr h w') :
    h ∈ Z1S (mu F N) S.set := by
  refine ⟨hh.1, fun w hw x hx => ?_⟩
  by_cases t : w ∈ T
  swap; exact hh.2 w t x hx
  obtain ⟨w', e, u⟩ := u w t hw
  obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 e
  lift g to F.G using hg
  have := muCocycle_apply_mul hh.1 g (g⁻¹ * x * g)
  rw [u (g⁻¹ * x * g) (Place.mem_I_smul.1 hx), show g * (g⁻¹ * x * g) = x * g by group, muCocycle_apply_mul hh.1, ε_of_I hw hx] at this
  simpa using this

theorem lower_add (hh : h ∈ Z1S (mu F N) (S.add w).set) (u : Unr h w) : h ∈ Z1S (mu F N) S.set :=
  lower hh fun _ a b => ⟨w, F.prime_eq_iff.2 (Or.resolve_left a b), u⟩

theorem dε_memS : (fun g => rd N (F.dε g)) ∈ Z1S (mu F N) S.set :=
  ⟨dε_mem, fun _ hw g hg => by simp only [dε_eq_zero.2 (ε_of_I hw hg), map_zero]⟩

theorem ringHom_comp_mem_Z1S (f : ZMod N →+* ZMod M) (hh : h ∈ Z1S (mu F N) S.set) : (fun g => f (h g)) ∈ Z1S (mu F M) S.set :=
  ⟨cast_mem f hh.1, fun w hw g hg => by simp only [hh.2 w hw g hg, map_zero]⟩

theorem exists_div {n : ℕ} (f : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n)) (f₁ : ZMod (p ^ (n + 1)) →+* ZMod p) {h}
    (hh : h ∈ Z1S (mu F (p ^ (n + 1))) S.set) (z : ∀ g, f₁ (h g) = 0) :
    ∃ k ∈ Z1S (mu F (p ^ n)) S.set, (∀ g, k g = 0 ↔ h g = 0) ∧ (fun g => f (h g)) = p • k := by
  have : ∀ x, f₁ x = 0 → ∃ y, p * y = x := fun x e => by
    obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at e
    obtain ⟨y, rfl⟩ := e
    exact ⟨y, by simp⟩
  choose! d hd using this
  have e (g) := hd _ (z g)
  have i (g) : f (d (h g)) = 0 ↔ h g = 0 := by rw [← p_mul_eq_zero, e]
  refine ⟨fun g => f (d (h g)), ⟨⟨hh.1.1.comp₂ hh.1.1 fun x _ => f (d x), fun x y _ _ => ?_⟩,
    fun w hw g hg => (i g).2 (hh.2 w hw g hg)⟩, i, funext fun g => by simpa using congrArg f (e g).symm⟩
  rw [mu_apply, ← map_padicReduction f, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, ← p_mul_eq_zero]
  linear_combination e (x * y) - e x - rd (p ^ (n + 1)) (F.ε x : ℤ_[p]) * e y + muCocycle_apply_mul hh.1 x y

theorem additiveCharacter_eq_sum_incl_proj {χ : S.H → A} (c : χ ∈ Ch S.H A) (a : S.H) : χ a = ∑ v : S.primes, χ (S.incl v (S.proj v a)) := by
  rw [← additiveCharacter_prod c, S.prod_incl_proj]

theorem art_surjective_iff_homs_eq_zero : Surjective S.art ↔ ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, Van η w) → η = 0 := by
  constructor
  · intro s η m z
    obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl m
    have : (additiveCharacterHom c).comp S.art.toMonoidHom = 1 := S.hom_ext fun w hw g hg =>
      (congrArg (additiveCharacterHom c) (S.artin_loc hw ⟨g, hg.2⟩ hg.1)).trans (z w hw _ hg.1)
    exact funext fun g => (s (S.toCl g)).elim fun x e => (congrArg ξ e.symm).trans (DFunLike.congr_fun this x)
  · refine fun d => surjective_of_chars S.art.toMonoidHom fun ξ c z => (toCl_surjective _ _).forall.2 (congrFun (d _ (comp_mem_homs c) ?_))
    exact fun w hw g hg => (congrArg ξ (S.artin_loc hw g hg).symm).trans (z _)

theorem eq_zero_of_reps (s : Surjective S.art) (r : ∀ v : F.Prime, Ov v) {η : F.G → ZMod p} (m : η ∈ Z1S (mu F p) S.set)
    (z : ∀ v : S.primes, η ∈ B1 (mu F p) (r v).w.D) : η = 0 := by
  rw [mu_p] at z
  exact art_surjective_iff_homs_eq_zero.1 s η (homs_iff_mu.2 m) fun w hw =>
    van_of_prime (homs_iff_mu.2 m).1 (r _).eq (mem_B1_tr.1 (z ⟨_, S.prime_mem_primes.2 hw⟩))

structure Rel (r : ∀ v : F.Prime, Ov v) (a : S.H) (h : F.G → ZMod N) : Prop where
  mem : h ∈ Z1S (mu F N) S.set
  loc : ∀ v : S.primes, Rec (r v) (S.proj v a) h

variable {r : ∀ v : F.Prime, Ov v}

theorem additiveCharacter_eq_neg_sum_localPairing {h : S.primes → F.G → ZMod N} (l : ∀ v : S.primes, Rec (r v) (S.proj v a) (h v)) {χ} (c : χ ∈ Ch S.H (ZMod N))
    (y : F.G → ZMod N) (e : ∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → χ (S.loc w g) = y g) : χ a = -∑ v : S.primes, pr (r v).w y (h v) := by
  rw [additiveCharacter_eq_sum_incl_proj c, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ((l v).2 _ (comp_mem_additiveCharacters c (S.incl v))).trans (congrArg _ (localPairing_congr (fun g hg => ?_) _))
  rw [← e _ (r v).mem_lev g hg, Ov.loc_eq]; rfl

theorem apply_art_eq_neg_sum_pr {h : S.primes → F.G → ZMod N} (l : ∀ v : S.primes, Rec (r v) (S.proj v a) (h v)) {ξ} (c : ξ ∈ Ch S.LevelClassGroup (ZMod N)) :
    ξ (S.art a) = -∑ v : S.primes, pr (r v).w (ξ ∘ S.toCl) (h v) :=
  additiveCharacter_eq_neg_sum_localPairing l (comp_mem_additiveCharacters c S.art) _ fun _ hw g hg => congrArg ξ (S.artin_loc hw g hg)

namespace Rel
theorem mul (x : Rel r a h) (y : Rel r b k) : Rel r (a * b) (h + k) := ⟨add_mem x.1 y.1, fun v => (x.2 v).mul (y.2 v)⟩
theorem pow (x : Rel r a h) (n : ℕ) : Rel r (a ^ n) (n • h) := ⟨nsmul_mem x.1 n, fun v => (x.2 v).pow n⟩
theorem cast (x : Rel r a h) (f : ZMod N →+* ZMod M) : Rel r a fun g => f (h g) := ⟨ringHom_comp_mem_Z1S f x.1, fun v => (x.2 v).cast f⟩
theorem additiveCharacter_eq_of_rel (x : Rel r a h) (y : Rel r b h) {χ} (c : χ ∈ Ch S.H (ZMod N)) : χ a = χ b := by
  rw [additiveCharacter_eq_sum_incl_proj c a, additiveCharacter_eq_sum_incl_proj c b]
  exact Finset.sum_congr rfl fun v _ => ((x.2 v).2 _ (comp_mem_additiveCharacters c (S.incl v))).trans ((y.2 v).2 _ (comp_mem_additiveCharacters c (S.incl v))).symm
theorem unique {η η' : F.G → ZMod p} (x : Rel r a η) (s : Surjective S.art) (y : Rel r a η') : η = η' :=
  sub_eq_zero.1 (eq_zero_of_reps s r (sub_mem x.1 y.1) fun v => (x.2 v).sub_mem (y.2 v))
theorem art (x : Rel r a h) (ξ) (c : ξ ∈ Ch S.LevelClassGroup (ZMod N)) : ξ (S.art a) = 0 := by
  rw [apply_art_eq_neg_sum_pr x.2 c, neg_eq_zero]
  exact sum_pair (complex F) S.isLevel (isReps S r) isDual.1 (homs_iff.1 (comp_mem_homs c)) x.1
end Rel

variable (N r) in
theorem exists_rel (ha : a ∈ S.U) : ∃ h : F.G → ZMod N, Rel r a h := by
  choose x hx using fun v : S.primes => exists_reciprocity_cocycle N (r v) (S.proj v a)
  obtain ⟨h, m, e⟩ := exists_global (complex F) S.isLevel (isReps S r) (isDual (N := N)).flip
    (fun w hw g hg m => by simp [ε_of_I hw hg]) x (fun v => (hx v).1) fun y hy => by
      obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl (homs_iff.2 hy)
      rw [← additiveCharacter_one c, ← S.mem_U.1 ha, apply_art_eq_neg_sum_pr hx c, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => pair_flip isDual.1 (Z1_anti le_top hy.1) (hx v).1
  exact ⟨h, m, fun v => (hx v).congr (e v)⟩

variable (r) in
theorem exists_unit (s : Surjective S.art) (hh : h ∈ Z1S (mu F N) S.set) : ∃ a ∈ S.U, Rel r a h := by
  obtain ⟨a, x⟩ : ∃ a : S.H, Rel r a h := by
    choose a ha using fun v : S.primes => exists_rec (r v) (Z1_anti le_top hh.1)
    exact ⟨a, hh, ha⟩
  obtain ⟨b, e⟩ := s.exists.1 (exists_pow_iff.2 x.art)
  refine ⟨a / b ^ N, S.mem_U.2 (by simp [e]), hh, fun v => ⟨(x.2 v).1, fun χ c => ?_⟩⟩
  simp [additiveCharacter_div c, additiveCharacter_pow c, (x.2 v).2 χ c]

theorem isClosed_U (S : F.Lev) : IsClosed (S.U : Set S.H) := isClosed_singleton.preimage S.art.continuous

theorem exists_pow_unit (s : Surjective S.art) (ha : a ∈ S.U) (z : Rel r a (0 : F.G → ZMod p)) : ∃ b ∈ S.U, b ^ p = a := by
  refine mem_of_chars (x := a) (S.U.map (powMonoidHom p)) ((isClosed_U S).isCompact.image (continuous_pow p)).isClosed fun n χ c e => ?_
  obtain ⟨h, x⟩ := exists_rel (p ^ (n + 1)) r ha
  have f : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) := ZMod.castHom (pow_dvd_pow p n.le_succ) _
  have f₁ : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) _
  obtain ⟨k, m, -, d⟩ := exists_div f f₁ x.1 (congrFun ((x.cast f₁).unique s z))
  obtain ⟨b, hb, y⟩ := exists_unit r s m
  exact ((x.cast f).additiveCharacter_eq_of_rel (d ▸ y.pow p) c).trans (e _ ⟨b, hb, rfl⟩)

def root (S : F.Lev) : S.H := fun v => rt v.1
@[simp] theorem proj_root (v : S.primes) : S.proj v (root S) = rt v.1 := rfl
theorem rel_root : Rel chosenPlaceAbove₃ (root S) F.σ := ⟨homs_iff_mu.1 S.σ_mem, fun v => rec_σ v.1⟩
theorem root_mem : root S ∈ S.U :=
  S.mem_U.2 (eq_one_of_chars fun n => Rel.art (r := chosenPlaceAbove₃) ⟨dε_memS, fun v => reciprocity_rt (p ^ n) v.1⟩)

def Orth (w : Place p) (X : Subgroup (𝔾 p)) (h : F.G → ZMod N) : Prop :=
  ∀ y ∈ Z1 (tr F N) w.D, (∀ g : F.G, ↑g ∈ X → y g = 0) → pr w y h = 0

theorem Orth.mem_B1 (o : Orth w ⊥ h) (hh : h ∈ Z1 (mu F N) w.D) : h ∈ B1 (mu F N) w.D :=
  mem_B1_of_pair isDual.flip hh fun y hy => by
    rw [pair_flip isDual.1 hy hh, neg_eq_zero]
    exact o y hy fun g e => (congrArg y (Subtype.ext e : g = 1)).trans (Z1.map_one hy)

theorem extend {ι : Type} [Fintype ι] {v : ι → Place p} (hv : IsReps F.G S.set v) (X : ι → Subgroup (𝔾 p)) (x : ι → F.G → ZMod N)
    (hx : ∀ i, x i ∈ Z1 (tr F N) (v i).D) (h0 : ∀ h ∈ Z1S (mu F N) S.set, (∀ i, Orth (v i) (X i) h) → ∑ i, pr (v i) (x i) h = 0) :
    ∃ f ∈ Z1S (tr F N) S.set, ∀ i (g : F.G), ↑g ∈ (v i).D → ↑g ∈ X i → f g = x i g := by
  classical
  have := PP.neZero N
  have := finite_Z1S (isDual (N := N)).right S.isLevel.1
  have loc (h : Z1S (mu F N) S.set) (i) : h.1 ∈ Z1 (mu F N) (v i).D := Z1_anti le_top h.2.1
  have add (y : ι → F.G → ZMod N) (hy : ∀ i, y i ∈ Z1 (tr F N) (v i).D) (a b : Z1S (mu F N) S.set) :=
    (Finset.sum_congr (s₁ := .univ) rfl fun i _ => localPairing_add_right₂ (hy i) (loc a i) (loc b i)).trans Finset.sum_add_distrib
  obtain ⟨y, e⟩ := exists_of_ker (fun (y : ∀ i, ↥(Z1 (tr F N) (v i).D ⊓ B1 (tr F N) (X i))) (h : Z1S (mu F N) S.set) => ∑ i, pr (v i) (y i).1 h.1)
    (fun a b h => (Finset.sum_congr rfl fun i _ => localPairing_add_left₂ (a i).2.1 (b i).2.1 (loc h i)).trans Finset.sum_add_distrib)
    (fun y => add _ fun i => (y i).2.1) (fun h => ∑ i, pr (v i) (x i) h.1) (add x hx) fun h hh => h0 h h.2 fun i y hy z => by
      have := hh (Pi.single i ⟨y, hy, mem_B1_tr.2 z⟩)
      rwa [Fintype.sum_eq_single i fun j hj => by
        rw [Pi.single_eq_of_ne hj]; exact localPairing_eq_zero_of_left (fun _ _ => rfl) (loc h j), Pi.single_eq_same] at this
  have m (i) := sub_mem (hx i) (y i).2.1
  obtain ⟨f, hf, hB⟩ := exists_global (complex F) S.isLevel hv isDual (fun _ _ _ _ _ => rfl) _ m fun h hh => by
    have := (Finset.sum_congr (s₁ := .univ) rfl fun i _ => localPairing_add_left₂ (m i) (y i).2.1 (loc ⟨h, hh⟩ i)).trans Finset.sum_add_distrib
    rw [e] at this
    simpa using this
  exact ⟨f, hf, fun i g hg hX => by simpa [mem_B1_tr.1 (y i).2.2 g hX, sub_eq_zero] using mem_B1_tr.1 (hB i) g hg⟩

theorem exists_ramified (s : Surjective S.art) (hw : w ∉ S) :
    ∃ ξ ∈ Ch (S.add w).LevelClassGroup (ZMod p), ∀ g : F.G, ↑g ∈ w.I → ξ ((S.add w).toCl g) = rd p (w.tame g) := by
  have t {H} : (fun g : F.G => rd p (w.tame g)) ∈ Z1 (tr F p) H := mu_p (F := F) ▸ tame_mem
  obtain ⟨f, m, e⟩ := extend (S := S.add w) (AppS.Points.isReps_add S.isLevel.stable (isReps S chosenPlaceAbove₃) hw) (·.elim w.I fun _ => ⊥) _
    (fun _ => t) fun h hh o => by
      have u := unr_of_orth (fun e => hw (S.isLevel.pPlaces_subset e)) (Z1_anti le_top (mu_p (F := F) ▸ hh.1)) (o none)
      rw [eq_zero_of_reps s chosenPlaceAbove₃ (lower_add hh u) fun v => Orth.mem_B1 (o (some v)) (Z1_anti le_top hh.1)]
      exact Finset.sum_eq_zero fun i _ => localPairing_eq_zero_of_coboundary t (zero_mem _)
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl (homs_iff.2 m)
  exact ⟨ξ, c, fun g hg => e none g (w.I_le_D hg) hg⟩

theorem vanish_ker {V : Set (Place p)} (hd : ∀ w ∈ V, w.IsDeep F.G)
    (h1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ V, Van η w) → ∃ c : ZMod p, η = c • F.σ) (n : ℕ) :
    ∀ h ∈ Z1S (mu F (p ^ n)) S.set, (∀ w ∈ V, Van h w) → ∀ g, F.dε g = 0 → h g = 0 := by
  induction n with
  | zero => exact fun _ _ _ _ _ => Subsingleton.elim (α := ZMod 1) _ _
  | succ n ih =>
    intro h hh z g hg
    have f₁ : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) _
    obtain ⟨c, e⟩ := h1 _ (homs_iff_mu.2 (ringHom_comp_mem_Z1S f₁ hh)) fun w hw g hg => by simp only [z w hw g hg, map_zero]
    obtain ⟨c, rfl⟩ := ZMod.ringHom_surjective f₁ c
    obtain ⟨k, m, i, -⟩ := exists_div (ZMod.castHom (pow_dvd_pow p n.le_succ) _) f₁ (sub_mem hh (smul_mem' c dε_memS)) fun g => by
      simpa [map_padicReduction, sub_eq_zero, Fld.σ, ringHom_apply_eq_rd (PadicInt.toZMod (p := p))] using congrFun e g
    simpa [i, hg] using ih k m (fun w hw x hx => by simp [i, z w hw x hx, isDeep_iff_dε.1 (hd w hw) x hx]) g hg

theorem exists_hom {V : Set (Place p)} (hV : IsStable F.G V) (hd : ∀ w ∈ V, w ∈ S ∧ w.IsDeep F.G)
    (h1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ V, Van η w) → ∃ c : ZMod p, η = c • F.σ) (f : S.H →* Multiplicative ℤ_[p]) :
    ∃ η ∈ S.homs ℤ_[p], ∀ w ∈ S, w ∉ V → ∀ g : F.G, ↑g ∈ w.D → η g = (f (S.loc w g)).toAdd := by
  have hT : IsLevel F.G (S.set \ V) :=
    ⟨S.isLevel.1.diff hV, fun w a => ⟨S.isLevel.pPlaces_subset a, fun b => (hd w b).2.1.not_mem_pPlaces a⟩⟩
  obtain ⟨n, v, hv⟩ := hT.1.exists_reps
  obtain ⟨η, e, u⟩ := Aux.AuxiliaryPrimeExistence₃.extend_padic (Q := V) F.odd (complex F) hT ⟨hV, S.isLevel.finite.subset (Set.image_mono fun w a => (hd w a).1)⟩
    Set.disjoint_sdiff_left hv (fun _ => Set.univ) 1 (fun n h hh b _ g hg => by
      rw [one_smul]
      refine vanish_ker (fun w a => (hd w a).2) h1 n h ⟨hh.1, fun w a => hh.2 w fun b => a b.1⟩ (fun w hw x hx => ?_) g (dε_eq_zero.2 hg)
      obtain ⟨m, hm⟩ := b w hw
      simpa [Aux.AuxiliaryPrimeExistence₃.epsMod_apply, show eps p x = 1 from (hd w hw).2.2 ⟨hx, x.2⟩] using hm x hx)
    fun i => .comp ⟨f, IsFiniteZpModule.continuous f⟩ (S.locHom (v i))
  refine ⟨fun g => (η g).toAdd, S.mem_homs_padic.2 ⟨map_mul η, η.continuous,
    fun w hw => u w fun a => hw (a.elim (·.1) (hd w · |>.1))⟩, fun w a b x hx => congrArg _ ?_⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w ⟨a, b⟩
  lift g to F.G using hg
  have : η (g⁻¹ * x * g) = f (S.loc (v i) (g.1⁻¹ * x * g)) :=
    (e i (g⁻¹ * x * g) (Place.mem_D_smul.1 hx) trivial).trans (pow_one _)
  rw [← S.loc_smul g.2] at this
  simpa [mul_assoc] using this

theorem new_pair {q : Marked p} (hq : IsNew S q) (c : ZMod N) : ∃ x ∈ Z1 (tr F N) q.w.D, (∀ g : F.G, ↑g = q.τ → x g = c) ∧
    ∀ h ∈ Z1 (mu F N) ⊤, Orth q.w q.w.I h → Unr h q.w ∧ pr q.w x h = c * h ⟨q.φ, hq.deep.isFrob.mem⟩ := by
  have d := hq.deep
  have e {g : F.G} (hg : ↑g ∈ q.w.D) (m) : mu F N g m = m := by simp [show F.ε g = 1 from d.deep.2 ⟨hg, g.2⟩]
  have t : (fun g : F.G => rd N (q.w.tame g)) ∈ Z1 (tr F N) q.w.D :=
    ⟨tame_mem.1, fun a b ha hb => (tame_mem.2 a b ha hb).trans (congrArg _ (e ha _))⟩
  refine ⟨_, smul_mem' c t, fun g a => by simp [a, hq.tame], fun h hh o => ?_⟩
  have key {y} (hy : y ∈ Z1 (tr F N) q.w.D) : pr q.w y h = y ⟨_, d.isTau.1.2⟩ * h ⟨_, d.isFrob.mem⟩ - y ⟨_, d.isFrob.mem⟩ * h ⟨_, d.isTau.1.2⟩ := by
    have := pair_deep isDual.1 d (q.w.I_le_D.trans hq.one) hy (Z1_anti le_top hh) (τ := ⟨_, d.isTau.1.2⟩) (φ := ⟨_, d.isFrob.mem⟩) rfl rfl
    simp only [hq.tame] at this
    rwa [pmul_one (PP.tors N), e (q.w.I_le_D d.isTau.1.1), e d.isFrob.mem_D] at this
  obtain ⟨u, u1, u2, u3⟩ := exists_unr N (φ := ⟨_, d.isFrob.mem⟩) d.isFrob
  have z : h ⟨_, d.isTau.1.2⟩ = 0 := by simpa [o u u1 u2, u3, u2 ⟨_, d.isTau.1.2⟩ d.isTau.1.1] using key u1
  obtain ⟨Z, cZ, hZ⟩ := Aux.AuxiliaryPrimeExistence₃.exists_zeros hh
  exact ⟨fun g hg => (hZ g trivial).1 (d.isTau.I_le d.moving cZ ((hZ _ trivial).2 z) ⟨hg, g.2⟩), by
    rw [key (smul_mem' c t), z]; simp [hq.tame]⟩

theorem exists_pair_hom {q q' : Marked p} (hq : IsNew S q) (hq' : IsNew (S.add q.w) q') {h : F.G} (hh : h ∈ ⁅F.ε.ker, F.ε.ker⁆)
    (hφ : (q.φ * h)⁻¹ * q'.φ ∈ ramKer F.G S.set) :
    ∃ η ∈ ((S.add q.w).add q'.w).homs ℤ_[p], (∀ w ∈ S, Van η w) ∧ (∀ g : F.G, ↑g = q.τ → η g = 1) ∧ ∀ g : F.G, ↑g = q'.τ → η g = -1 := by
  have key (n : ℕ) : ∃ η ∈ Z1S (tr F (p ^ n)) ((S.add q.w).add q'.w).set,
      (∀ w ∈ S, Van η w) ∧ (∀ g : F.G, ↑g = q.τ → η g = 1) ∧ ∀ g : F.G, ↑g = q'.τ → η g = -1 := by
    obtain ⟨x, x1, x2, x3⟩ := new_pair hq (1 : ZMod (p ^ n))
    obtain ⟨y, y1, y2, y3⟩ := new_pair hq' (-1 : ZMod (p ^ n))
    obtain ⟨f, m, e⟩ := extend (S := (S.add q.w).add q'.w) (AppS.Points.isReps_add (S.add q.w).isLevel.stable
      (AppS.Points.isReps_add S.isLevel.stable (isReps S chosenPlaceAbove₃) hq.notMem) hq'.notMem) (·.elim q'.w.I (·.elim q.w.I fun _ => ⊤))
      (·.elim y (·.elim x fun _ => 0)) (by rintro (_ | _ | v); exacts [y1, x1, zero_mem _]) fun k hk o => by
        obtain ⟨u, a⟩ := x3 k hk.1 (o (some none))
        obtain ⟨u', b⟩ := y3 k hk.1 (o none)
        have m := lower_add (lower_add hk u') u
        obtain ⟨Z, cZ, hZ⟩ := Aux.AuxiliaryPrimeExistence₃.exists_zeros hk.1
        have z1 := (ramKer_le_iff S.isLevel.stable cZ).2 (fun w hw g hg => (hZ ⟨g, hg.2⟩ trivial).2 (m.2 w hw _ hg.1)) hφ
        have z2 : ↑h ∈ Z := (Subgroup.commutator_le (H₃ := Z.subgroupOf F.G)).2 (fun s (hs : F.ε s = 1) t (ht : F.ε t = 1) =>
          (hZ (s * t * s⁻¹ * t⁻¹) trivial).2 (by
            have := muCocycle_apply_mul hk.1 (s * t * s⁻¹ * t⁻¹) (t * s)
            rw [show s * t * s⁻¹ * t⁻¹ * (t * s) = s * t by group, muCocycle_apply_mul hk.1 s, muCocycle_apply_mul hk.1 t] at this
            simp only [map_mul, map_inv, hs, ht, inv_one, mul_one, Units.val_one, map_one] at this
            linear_combination -this)) hh
        let φ : F.G := ⟨_, hq.deep.isFrob.mem⟩
        let φ' : F.G := ⟨_, hq'.deep.isFrob.mem⟩
        have := muCocycle_apply_mul hk.1 (φ * h) ((φ * h)⁻¹ * φ')
        rw [mul_inv_cancel_left, (hZ ((φ * h)⁻¹ * φ') trivial).1 z1, muCocycle_apply_mul hk.1, (hZ h trivial).1 z2] at this
        simp only [Fintype.sum_option, Option.elim]
        rw [a, b, Finset.sum_eq_zero fun v _ => localPairing_eq_zero_of_left (x := 0) (fun _ _ => rfl) (Z1_anti le_top hk.1)]
        linear_combination -this
    refine ⟨f, m, fun w hw => van_of_prime (homs_iff.2 m).1 (F.prime_place _)
      fun g hg => e (some (some ⟨_, S.prime_mem_primes.2 hw⟩)) g hg trivial, fun g a => ?_, fun g a => ?_⟩
    · have i : ↑g ∈ q.w.I := a ▸ hq.deep.isTau.1.1
      exact (e (some none) g (q.w.I_le_D i) i).trans (x2 g a)
    · have i : ↑g ∈ q'.w.I := a ▸ hq'.deep.isTau.1.1
      exact (e none g (q'.w.I_le_D i) i).trans (y2 g a)
  choose f m a b c using key
  obtain ⟨η, e⟩ := Aux.AuxiliaryPrimeExistence₃.exists_limit ((S.add q.w).add q'.w).isLevel.1 f m
  exact ⟨fun g => (η g).toAdd, (Fld.Lev.mem_homs_padic _).2 ⟨map_mul η, η.continuous,
    fun w hw g hg => e g 0 fun n => by simp [(m n).2 w hw g hg]⟩, fun w hw g hg => e g 0 fun n => by simp [a n w hw g hg],
    fun g hg => e g 1 fun n => by simp [b n g hg], fun g hg => e g (-1) fun n => by simp [c n g hg]⟩

end ArtinAllFields.BaseChange₃.UnitsAndCharacters
