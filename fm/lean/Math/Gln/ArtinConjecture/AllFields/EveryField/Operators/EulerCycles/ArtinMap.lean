import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.KernelFarValues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.FixedLevelCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.MatricesNearIdentity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
open Filter Topology Function ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble (QPlace Place ofAbsGaloisRat toAbsoluteGalois GQ)
open ArtinSoluble.Z.K.Ad (val)
open ArtinSoluble.L.Op (idele)
variable {p : ℕ} [Fact p.Prime]

section
variable {K : IntermediateField ℚ ArtinSoluble.Qb} {M : Type} [NumberField K] [CommMonoid M] {S : Set (Pl K)} {v : Pl K}

theorem evU_idele (x) : evU v (idele v x) = x := Units.ext (ArtinSoluble.L.Op.AdelicRules.ev_idele _)

theorem part_eq (a : (Af K)ˣ) : part {v} a = idele v (evU v a) := idele_ext fun u => by
  rcases eq_or_ne u v with rfl | n
  · simp [evU_idele]
  · rw [evalUnits_part, if_neg (by simpa)]; exact Units.ext (ArtinSoluble.L.Op.AdelicRules.ev_idele_ne n _).symm

theorem near_unit : ∀ᶠ a : (Af K)ˣ in 𝓝 1, ∀ v, val v a.val = 1 := by
  have h : ∀ᶠ a : (Af K)ˣ in 𝓝 1, ∀ v, val v a.val ≤ 1 := (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_val).mem_nhds fun v => (val v).map_one.le
  filter_upwards [h, continuous_inv.tendsto' 1 1 inv_one h] with a h k v
  exact eq_one_of_one_le_mul_left (h v) (k v) (by rw [← map_mul, a.mul_inv, map_one])

theorem near_ev (v : Pl K) : ∀ᶠ a : (Af K)ˣ in 𝓝 1, ‖(evU v a).val - 1‖ < 1 :=
  have : Continuous fun a : (Af K)ˣ => (evU v a).val := (RestrictedProduct.continuous_eval v).comp Units.continuous_val
  (this.sub continuous_const).norm.continuousAt.eventually_lt_const (by simp)

theorem near_part (fin : S.Finite) {f g : (Af K)ˣ →* M} (h : ∀ v ∈ S, ∀ᶠ a in 𝓝 1, f (part {v} a) = g (part {v} a)) : ∀ᶠ a in 𝓝 1, f (part S a) = g (part S a) := by
  filter_upwards [fin.eventually_all.2 h] with a h
  rw [← Sh.FixedFieldPlaces.prod_part a fin, map_prod, map_prod]
  exact Finset.prod_congr rfl fun v m => h v (fin.mem_toFinset.1 m)

theorem near_tame {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] (f : (Af K)ˣ →* G) (hv : v ∉ wild p K) : ∀ᶠ a in 𝓝 1, f (part {v} a) = 1 := by
  have n : ‖(p : v.adicCompletion K)‖ = 1 := by simpa only [map_natCast] using (NumberField.FinitePlace.norm_eq_one_iff_notMem K v _).2 hv
  filter_upwards [near_ev v] with a lt
  refine ArtinSoluble.IsFiniteZpModule.eq_one fun U => ?_
  obtain ⟨j, m⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
  obtain ⟨y, e, -⟩ := Sh.Meta.MetaplecticWeights.exists_root (F := v.adicCompletion K) (q := p ^ j) (u := evU v a) (by rwa [Nat.cast_pow, norm_pow, n, one_pow, one_pow]) (.one_left _)
  rw [show part {v} a = part {v} (idele v y ^ p ^ j) by rw [part_eq, part_eq, map_pow, evU_idele, e], map_pow, map_pow]
  exact m _

theorem smooth_of {f : (Af K)ˣ →* M} (h : ∀ᶠ a in 𝓝 1, f a = 1) : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
  rw [← map_mul_left_nhds_one, eventually_map]
  exact h.mono fun b e => by rw [map_mul, e, mul_one]
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) (S : F.Lev)

def lv : Set (Pl 𝔫.fld) := 𝔫.lev S 0
def un (P : QPlace) : Pl 𝔫.fld := Sh.FieldType₂.under 𝔫.fld P
theorem un_surjective : Surjective (un 𝔫) := Sh.FieldType₂.under_surjective _
def pr (v : Pl 𝔫.fld) : F.Prime := F.prime (.ofQ p (surjInv (un_surjective 𝔫) v))
def rc : (Af 𝔫.fld)ˣ →* S.LevelClassGroup := (𝔫.limCl S).comp (Pi.constMonoidHom ℕ _)
def lc : (Af 𝔫.fld)ˣ →* S.H := (𝔫.lim S).comp (Pi.constMonoidHom ℕ _)

theorem char_ofQ (P) : (Place.ofQ p P).char = .const P.char := Place.char_ofSeq _
theorem un_mem_wild_iff_char_eq {q} (h : q.Prime) {P} : un 𝔫 P ∈ wild q 𝔫.fld ↔ P.char = q := have := Fact.mk h; Sh.FieldType₂.under_wild _ P
theorem pl_pr_eq_self (v m) : 𝔫.pl (pr 𝔫 v) m = v := (𝔫.gen_const _ m).trans (surjInv_eq (un_surjective 𝔫) v)
theorem proj_unitOfPlace_eq_prime (P) : pr 𝔫 (un 𝔫 P) = F.prime (.ofQ p P) := (𝔫.existsUnique_prime fun _ => un 𝔫 P).unique (.of_forall (pl_pr_eq_self 𝔫 _)) (.of_forall (𝔫.gen_const P))
theorem isFixed_place_pr (v) : (pr 𝔫 v).place.IsFixed := ⟨_, by rw [pr, ← F.mover_smul, Place.char_smul]; exact char_ofQ _⟩

theorem exists_eq_pr_of_isFixed {v : F.Prime} (h : v.place.IsFixed) : ∃ u, v = pr 𝔫 u := by
  obtain ⟨P, -, ⟨g, e, k⟩, -⟩ := h.exists_qPlace
  refine ⟨un 𝔫 P, ?_⟩
  rw [proj_unitOfPlace_eq_prime, ← F.prime_place v, F.prime_eq_iff]
  exact ⟨g, 𝔫.eq.ge (show toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup from (show toAbsoluteGalois p g = 1 from e) ▸ one_mem _), by rw [k]⟩

variable {S}

theorem eps_eq {a g} (h : rc 𝔫 S a = S.toCl g) : eps p .univ ℤ_[p] a = F.ε g := by
  obtain ⟨g', e, t⟩ := 𝔫.exists_artin fun _ => a
  rw [← S.desc_toCl S.has_ε, ← (e S).symm.trans h, S.desc_toCl S.has_ε]
  exact tendsto_const_nhds_iff.1 t

variable (fx : ∀ w ∈ S, w.IsFixed)
include fx

theorem lev_eq (m) : 𝔫.lev S m = lv 𝔫 S := Sh.FixedFieldPlaces.lev_fixed 𝔫 (fun _ h => (exists_eq_pr_of_isFixed 𝔫 (fx _ (S.mem_primes.1 h))).elim fun _ e => ⟨_, e⟩) m

theorem mem_level_iff₂ {v} : v ∈ lv 𝔫 S ↔ pr 𝔫 v ∈ S.primes := by
  obtain ⟨m, h⟩ := (𝔫.mem_lev S (pr 𝔫 v)).exists
  rwa [pl_pr_eq_self, lev_eq 𝔫 fx] at h

theorem un_mem_level_iff {P} : un 𝔫 P ∈ lv 𝔫 S ↔ Place.ofQ p P ∈ S := by rw [mem_level_iff₂ 𝔫 fx, proj_unitOfPlace_eq_prime, S.prime_mem_primes]

def primes : {v // v ∉ lv 𝔫 S} ≃ {v : F.Prime // v.place.IsFixed ∧ v ∉ S.primes} := .ofBijective (fun v => ⟨pr 𝔫 v, isFixed_place_pr 𝔫 _, mt (mem_level_iff₂ 𝔫 fx).2 v.2⟩)
  ⟨fun a b e => Subtype.ext ((pl_pr_eq_self 𝔫 a 0).symm.trans ((congrArg (𝔫.pl ·.1 0) e).trans (pl_pr_eq_self 𝔫 b 0))),
    fun ⟨v, f, n⟩ => by obtain ⟨u, rfl⟩ := exists_eq_pr_of_isFixed 𝔫 f; exact ⟨⟨u, mt (mem_level_iff₂ 𝔫 fx).1 n⟩, rfl⟩⟩

theorem rc_unif {v} (hv : v ∉ lv 𝔫 S) : rc 𝔫 S (unif v) = S.toCl (Gal.frob (pr 𝔫 v)) := by
  have := (𝔫.isLimCl S).frob _ (mt ((mem_level_iff₂ 𝔫 fx).trans S.mem_primes).2 hv) _ (Sh.FixedFieldPlaces.isFrob_frob _)
  simp only [F.prime_place, pl_pr_eq_self] at this
  exact this

theorem rc_part {T : Set (Pl 𝔫.fld)} {a : (Af 𝔫.fld)ˣ} (h : ∀ v ∉ lv 𝔫 S, v ∈ T → Sh.FixedFieldPlaces.lg v a = 0) : rc 𝔫 S (part T a) = S.art (lc 𝔫 S (part T a)) :=
  have : IsSUnit (lv 𝔫 S) (part T a) := (Sh.FixedFieldPlaces.sunit_iff _).2 fun v n => by rw [Sh.FixedFieldPlaces.lg_part_eq_ite]; exact ite_eq_right_iff.2 (h v n)
  (𝔫.isLimCl S).unram _ (.of_forall fun m => by rw [lev_eq 𝔫 fx]; exact this)

theorem rc_unram {a} (h : IsSUnit (lv 𝔫 S) a) : rc 𝔫 S (part (lv 𝔫 S)ᶜ a) = 1 := by
  have k v (m : v ∈ lv 𝔫 S) : part {v} (part (lv 𝔫 S)ᶜ a) = 1 := by rw [part_part, Set.singleton_inter_eq_empty.2 (by simpa), part_empty]
  rw [rc_part 𝔫 fx fun v n _ => (Sh.FixedFieldPlaces.sunit_iff _).1 h v n, show lc 𝔫 S (part (lv 𝔫 S)ᶜ a) = 1 from 𝔫.lim_one S _ fun v h => .of_forall fun m => k _ ((lev_eq 𝔫 fx m).le ⟨v, h, rfl⟩), map_one]

theorem rc_near : ∀ᶠ a in 𝓝 1, rc 𝔫 S a = rc 𝔫 S (part (lv 𝔫 S) a) := near_unit.mono fun a h => by
  conv_lhs => rw [← part_mul_compl (T := lv 𝔫 S) a, map_mul, rc_unram 𝔫 fx fun v _ => h v, mul_one]

theorem rc_pow {n : ℕ} (h : n ≠ 0) : ∀ᶠ a in 𝓝 1, ∃ g, rc 𝔫 S a = g ^ n := by
  have := NeZero.mk h
  filter_upwards [rc_near 𝔫 fx, Sh.FixedFieldPlaces.pows_nhds (T := lv 𝔫 S) (𝔫.isLev S 0).1 n] with a e ⟨y, k⟩
  exact ⟨_, by rw [e, ← k, map_pow]⟩

omit fx in
theorem rc_princ (u) : rc 𝔫 S (princ u) = 1 := (𝔫.isLimCl S).princ fun _ => u

theorem isClassFn (U : OpenSubgroup S.LevelClassGroup) (g) : IsClassFn (lv 𝔫 S) fun a => rc 𝔫 S a / g ∈ U := by
  refine ⟨?_, by simp [rc_princ], by simp +contextual [rc_unram 𝔫 fx]⟩
  obtain ⟨j, m⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
  have := (smooth_of (f := (QuotientGroup.mk' U.toSubgroup).comp (rc 𝔫 S)) ((rc_pow 𝔫 fx (NeZero.ne (p ^ j))).mono fun a ⟨g, e⟩ => (QuotientGroup.eq_one_iff _).2 (e ▸ m g))).comp (· = ↑g)
  simpa [comp_def, QuotientGroup.eq_iff_div_mem] using this

def weil {P} (w : (ArtinSoluble.Z.PadicHeckeCharacter.pt 𝔫.fld P).W) : F.G := ⟨ofAbsGaloisRat p w.1, 𝔫.eq.ge (show toAbsoluteGalois p _ ∈ 𝔫.fld.fixingSubgroup by rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]; exact ArtinSoluble.Z.PadicHeckeCharacter.mem_grp w)⟩

theorem of_weil {P} (m : un 𝔫 P ∈ lv 𝔫 S) {a} {w : (ArtinSoluble.Z.PadicHeckeCharacter.pt 𝔫.fld P).W} (e : ArtinSoluble.Z.PadicHeckeCharacter.recip 𝔫.fld P w = evU (un 𝔫 P) a) :
    (weil 𝔫 w).1 ∈ (Place.ofQ p P).D ∧ lc 𝔫 S (part {un 𝔫 P} a) = S.loc (.ofQ p P) (weil 𝔫 w) ∧ rc 𝔫 S (part {un 𝔫 P} a) = S.toCl (weil 𝔫 w) := by
  have D : (weil 𝔫 w).1 ∈ (Place.ofQ p P).D := Place.ofAbsGaloisRat_mem_D_ofQ.2 (by have : w.1 ∈ CharactersWithLocalConditions.Dec P.ideal := ((WeilDeligneTheory.weil.le _).2 w.2).1; exact P.D_eq.ge this)
  have e₁ : part {un 𝔫 P} (part {un 𝔫 P} a) = part {un 𝔫 P} a := by rw [part_part, Set.inter_self]
  have e₂ : evU (un 𝔫 P) (part {un 𝔫 P} a) = evU (un 𝔫 P) a := by simp
  have l : lc 𝔫 S (part {un 𝔫 P} a) = S.loc (.ofQ p P) (weil 𝔫 w) := 𝔫.lim_weil S (fun _ => P) (fun _ => w.1) _ fun _ => ⟨e₁, w, rfl, congrArg Units.val (e₂.trans e.symm)⟩
  exact ⟨D, l, by rw [rc_part 𝔫 fx (by rintro _ n rfl; exact (n m).elim), l, S.artin_loc ((un_mem_level_iff 𝔫 fx).1 m) _ D]⟩

end ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
