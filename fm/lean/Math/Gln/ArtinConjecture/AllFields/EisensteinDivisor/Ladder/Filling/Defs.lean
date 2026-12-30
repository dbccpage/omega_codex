import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.ArithmeticDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.FlagAlgebra
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling
open ArtinSoluble Gal IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R R' : Type} [CommRing O] [IsCoef p O] [CommRing A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [CommRing R'] [IsLocalRing R'] [Algebra A R'] {n : ℕ} {S : F.Lev}
  {x x' : Pt O (S.Tor (n + 1)) R} {γ : Fin (n + 1) → Fin (n + 1) → F.G} {w : Bool → S.primes}

@[ext] structure Dat (S : F.Lev) (n : ℕ) (R : Type) where
  t : Fin n → R
  x : F.G → El n R
  k : S.primes → Mat n R
  θ : S.H → Fin n → R

@[simps] def Dat.map {R R' : Type} (D : Dat S n R) (f : R → R') : Dat S n R' :=
  ⟨f ∘ D.t, fun g => (D.x g).map f, fun v => (D.k v).map f, fun a j => f (D.θ a j)⟩

def Dat.loc (D : Dat S n R) (v : S.primes) (g : F.G) : El n R := unipotentConj D.t (D.k v) (D.x g)

omit [IsLocalRing R] [IsLocalRing R'] in
theorem Dat.loc_map (D : Dat S n R) (f : R →+* R') (v g) : (D.map f).loc v g = (D.loc v g).map f := (map_uconj ..).symm

variable (x) in
def ch (i : Fin (n + 1)) : S.H →* R := ⟨⟨fun a => x.chr (S.emb i a), by simp⟩, by simp⟩

variable (x) in
def cut (j : Fin n) : S.H →* R := ⟨⟨fun a => aft j (ch x · a), by simp [aft]⟩, by simp [aft, Finset.prod_mul_distrib]⟩

theorem aft_ch_eq_cut (j a) : aft j (ch x · a) = cut x j a := rfl

variable (A) in
structure HasContinuousEntries (ρ : F.G → El n R) : Prop where
  y : ∀ i l, IsCont A fun g => (ρ g).y i l
  e : ∀ j, IsCont A fun g => (ρ g).e j

theorem HasContinuousEntries.const (c : El n R) : HasContinuousEntries A fun _ : F.G => c := ⟨fun _ _ => .const _, fun _ => .const _⟩

theorem HasContinuousEntries.hasContinuousEntries_gmul {ρ ρ' : F.G → El n R} (a : HasContinuousEntries A ρ) (b : HasContinuousEntries A ρ') (t) : HasContinuousEntries A fun g => groupLaw₂ t (ρ g) (ρ' g) := by
  let C : Subring (F.G → R) :=
    { carrier := {f | IsCont A f}, zero_mem' := IsCont.const 0, one_mem' := IsCont.const 1, add_mem' := IsCont.add,
      mul_mem' := IsCont.mul, neg_mem' := IsCont.neg }
  obtain ⟨z, e⟩ : ∃ z : El n C, ∀ g, z.map ((Pi.evalRingHom _ g).comp C.subtype) = Gal.groupLaw₂ t (ρ g) (ρ' g) :=
    ⟨Gal.groupLaw₂ (fun j => ⟨_, IsCont.const (t j)⟩) ⟨fun i l => ⟨_, a.y i l⟩, fun j => ⟨_, a.e j⟩⟩ ⟨fun i l => ⟨_, b.y i l⟩, fun j => ⟨_, b.e j⟩⟩,
      fun g => map_groupMul ..⟩
  simp only [← e]
  exact ⟨fun i l => (z.y i l).2, fun j => (z.e j).2⟩

theorem HasContinuousEntries.a {ρ : F.G → El n R} (h : HasContinuousEntries A ρ) (t j) : IsCont A fun g => (ρ g).a t j :=
  (IsCont.det (f := fun g => blk t j (ρ g).y) fun _ _ => (IsCont.const _).mul (h.y _ _)).sub ((IsCont.const _).mul (h.e j))

variable (A x γ) in
structure IsDef (D : Dat S n R) : Prop where
  seed : IsChainPt x.centre
  top : x.ContOver A
  t_mem : ∀ j, D.t j ∈ maximalIdeal R
  one : D.x 1 = 1
  mul : ∀ g h, D.x (g * h) = groupLaw₂ D.t (D.x g) (D.x h)
  cont : HasContinuousEntries A D.x
  unr : ∀ g ∈ inertiaOff F.G S.set, D.x g = 1
  diag : ∀ g i, (D.x g).y i i - globalCharacterAt x i g ∈ maximalIdeal R
  arrow : ∀ i l, Adj i l → S.toCl (γ i l) = 1 ∧ IsUnit ((D.x (γ i l)).y i l)
  uni : ∀ v, IsUni (!sd v.1) (D.k v)
  loc : ∀ v, ∀ g ∈ Dec v.1, IsTri (sd v.1) (D.loc v g) (ch x · (S.loc v.1.place g)) (D.θ (S.loc v.1.place g))
  θ_mul : ∀ a b j, D.θ (a * b) j = D.θ a j + D.θ b j - D.t j * D.θ a j * D.θ b j
  θ_tors : ∀ a, IsOfFinOrder a → ∀ j, D.θ a j = 0
  x_tors : ∀ a, IsOfFinOrder a → ∀ i, ch x i a = 1

variable (γ w) in
structure Normal (D : Dat S n R) : Prop where
  side : ∀ s, sd (w s).1 = s
  k : ∀ s, D.k (w s) = 1
  y : ∀ i l, Adj i l → (D.x (γ i l)).y i l = 1
  θ : ∀ c j, D.θ (S.sec c) j = 0

variable {D : Dat S n R}

theorem Normal.map (h : Normal γ w D) (f : R →+* R') : Normal γ w (D.map f) :=
  ⟨h.side, by simp [h.k], fun i l a => by simp [h.y i l a], by simp [h.θ]⟩

theorem IsDef.map (h : IsDef A x γ D) (f : R →+* R') [IsLocalHom f] (hf : ∀ a, f (algebraMap A R a) = algebraMap A R' a) :
    IsDef A (x.map f) γ (D.map f) where
  seed := by rw [Pt.centre_map]; exact h.seed
  top := h.top.imp fun x₀ a => ⟨a.1, fun μ => by rw [← hf, Pt.map_apply, ← map_sub, isUnit_map_iff]; exact a.2 μ⟩
  t_mem j := map_nonunit f _ (h.t_mem j)
  one := by simp [h.one]
  mul g g' := by rw [Dat.map_x, h.mul, map_groupMul]; rfl
  cont := ⟨fun i l => (h.cont.y i l).map (AlgHom.toLinearMap ⟨f, hf⟩), fun j => (h.cont.e j).map (AlgHom.toLinearMap ⟨f, hf⟩)⟩
  unr g m := by simp [h.unr g m]
  diag g i := by have := map_nonunit f _ (h.diag g i); rwa [map_sub] at this
  arrow i l a := (h.arrow i l a).imp_right (.map f)
  uni v := ⟨fun i l o => by simp [(h.uni v).1 i l o], by simp [(h.uni v).2]⟩
  loc v g m := by rw [Dat.loc_map]; exact (h.loc v g m).map f
  θ_mul := by simp [h.θ_mul]
  θ_tors a m := by simp [h.θ_tors a m]
  x_tors a m i := (congrArg f (h.x_tors a m i)).trans f.map_one

theorem IsDef.of_maps (f f' : R →+* R') [IsLocalHom f] (hf : ∀ a, f (algebraMap A R a) = algebraMap A R' a)
    (hf' : ∀ a, f' (algebraMap A R a) = algebraMap A R' a) (inj : ∀ a b, f a = f b → f' a = f' b → a = b) [IsNoetherianRing A]
    (h : IsDef A (x.map f) γ (D.map f)) (h' : IsDef A (x.map f') γ (D.map f')) : IsDef A x γ D := by
  have eq {a b} (k : ∀ f : R →+* R', IsDef A (x.map f) γ (D.map f) → f a = f b) : a = b := inj a b (k f h) (k f' h')
  have el {a b : El n R} (k : ∀ f : R →+* R', IsDef A (x.map f) γ (D.map f) → a.map f = b.map f) : a = b :=
    El.ext (Matrix.ext fun i l => eq fun f h => congr($(k f h).y i l)) (funext fun j => eq fun f h => congr($(k f h).e j))
  have co {u : F.G → R} (k : ∀ f : R →+* R', IsDef A (x.map f) γ (D.map f) → IsCont A fun g => f (u g)) : IsCont A u :=
    .of_injective (LinearMap.pi fun s : Bool => bif s then AlgHom.toLinearMap ⟨f, hf⟩ else AlgHom.toLinearMap ⟨f', hf'⟩)
      (fun a b e => inj a b (congrFun e true) (congrFun e false)) (.pi (Bool.forall_bool.2 ⟨k f' h', k f h⟩))
  exact
  { seed := Pt.centre_map x f ▸ h.seed
    top := h.top.imp fun x₀ a => ⟨a.1, fun μ u => a.2 μ (by rw [← hf, Pt.map_apply, ← map_sub]; exact u.map f)⟩
    t_mem j u := h.t_mem j (u.map f)
    one := el fun f h => by simpa using h.one
    mul g g' := el fun f h => by rw [map_groupMul]; exact h.mul g g'
    cont := ⟨fun i l => co fun f h => h.cont.y i l, fun j => co fun f h => h.cont.e j⟩
    unr g m := el fun f h => by simpa using h.unr g m
    diag g i u := h.diag g i (by have := u.map f; rwa [map_sub] at this)
    arrow i l a := (h.arrow i l a).imp_right (isUnit_map_iff f _).1
    uni v := ⟨fun i l o => eq fun f h => by simpa using (h.uni v).1 i l o, fun i => eq fun f h => by simpa using (h.uni v).2 i⟩
    loc v g m := ⟨fun i l o => eq fun f h => by simpa [Dat.loc_map] using (h.loc v g m).1 i l o,
      fun i => eq fun f h => by have := (h.loc v g m).2 i; rwa [Dat.loc_map] at this,
      fun j => eq fun f h => by have := (h.loc v g m).3 j; rw [map_mul, aft, map_prod]; rwa [Dat.loc_map] at this⟩
    θ_mul a b j := eq fun f h => by simpa using h.θ_mul a b j
    θ_tors a m j := eq fun f h => by simpa using h.θ_tors a m j
    x_tors a m i := eq fun f h => (h.x_tors a m i).trans f.map_one.symm }

theorem toCl_unr {g : F.G} (h : g ∈ inertiaOff F.G S.set) : S.toCl g = 1 :=
  let ⟨w, a, b⟩ := h; (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun _ k => k.2.2.2 w a b)

theorem hom_ext {M : Type} [CommMonoid M] {f f' : S.H →* M}
    (h : ∀ v : S.primes, ∀ g ∈ Dec v.1, f (S.loc v.1.place g) = f' (S.loc v.1.place g)) (a) : f a = f' a := by
  obtain ⟨g, m, rfl⟩ := S.exists_prod_loc a
  simp only [map_prod]; exact Finset.prod_congr rfl fun v _ => h v ⟨_, (m v).2⟩ (m v).1

theorem exists_desc {K : Subgroup (𝔾 p)} (hK : IsClosed (K : Set (𝔾 p))) {T : Set (Place p)} {M : Type} [CommMonoid M] (f : K →* M)
    (c : IsClosed {g | f g = 1}) {m : ℕ} (e : ∀ g, f g ^ p ^ m = 1) (u : ∀ g ∈ inertiaOff K T, f g = 1) :
    ∃ φ : Cl K T →* M, ∀ g, φ (toCl K T g) = f g := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  refine ⟨QuotientGroup.lift (clKer K T) f ((ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨f.ker, c⟩).ge.trans' (sInf_le_sInf ?_)), fun _ => rfl⟩
  rintro U ⟨o, l : f.ker ≤ U⟩
  exact ⟨o, ((Abelianization.commutator_subset_ker f.toHomUnits).trans f.ker_toHomUnits.le).trans l,
    ⟨m, fun g => l ((map_pow ..).trans (e g))⟩, fun w a g b => l (u g ⟨w, a, b⟩)⟩

variable (R) in
theorem exists_nil [IsArtinianRing R] : ∃ m : ℕ, ∀ r ∈ maximalIdeal R ^ m, r = 0 :=
  ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›).imp fun _ e _ h => e.le h

theorem p_mem (h : IsChainPt x.centre) : (p : R) ∈ maximalIdeal R := map_natCast x p ▸ h.seed.eis_le p_mem_eis

theorem p_res (h : IsChainPt x.centre) : (p : ResidueField R) = 0 := (residue_eq_zero_iff _).2 (p_mem h)

namespace IsDef
variable (h : IsDef A x γ D)
include h

def θHom (j : Fin n) : S.H →* CentreCoordinate (D.t j) := ⟨⟨fun a => ⟨D.θ a j⟩, CentreCoordinate.ext (h.θ_tors 1 .one j)⟩, fun a b => CentreCoordinate.ext (h.θ_mul a b j)⟩

theorem flag (v g) : groupLaw₂ D.t (D.x g) ⟨D.k v, 0⟩ = groupLaw₂ D.t ⟨D.k v, 0⟩ (D.loc v g) := (uconj_eq_iff (h.uni v)).1 rfl

theorem flag_y (v g) : triangularAlgebraMul D.t (D.x g).y (D.k v) = triangularAlgebraMul D.t (D.k v) (D.loc v g).y := congrArg El.y (h.flag v g)

theorem flag_e (v g j) : defect D.t j (D.x g).y (D.k v) + (D.x g).e j = defect D.t j (D.k v) (D.loc v g).y + (D.loc v g).e j := by
  simpa [groupLaw₂, minor_uni (h.uni v)] using congr($(h.flag v g).e j)

theorem res : IsDef A (x.map (residue R)) γ (D.map (residue R)) := h.map _ fun _ => rfl

theorem res_diag (g i) : residue R ((D.x g).y i i) = globalCharacterAt (x.map (residue R)) i g := Ideal.Quotient.eq.2 (h.diag g i)

theorem residue_ch_eq_globalCharacterAt {v : S.primes} {g} (m : g ∈ Dec v.1) (i) : residue R (ch x i (S.loc v.1.place g)) = globalCharacterAt (x.map (residue R)) i g := by
  simpa [residue_omul h.t_mem, omul_zero_diag₂, (h.uni v).2, h.res_diag, (h.loc v g m).diag] using congr(residue R ($(h.flag_y v g) i i)).symm

end IsDef
end ArtinAllFields.EisensteinLadder.FlagFilling
