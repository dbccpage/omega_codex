import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PrincipalCharts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LagrangianBlockRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.SplittingDefs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Charts R.Setting IsLocalRing BundleSplitting
open Rep (BoundaryRing boundaryRingReduction)

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {F : Forms D.toR (BoundaryRing D X.Λ)} {L B : D.Layer} {Q Q' : Finset D.Probe}
  {x : PrimeSpectrum (BoundaryRing D X.Λbar)} {θ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)}

variable (F θ) in
def Forms.KuriharaProportionalAtGaussPoint : Prop := ∀ s b {S} [IsFiniteZpModule p (Cl D.K.toSubgroup S)], D.IsLarge S → D.CStable S →
  ∀ {L : D.Layer} {Q} {U : OpenSubgroup (Cl D.K.toSubgroup S)}, L.Safe → L.Abelian → UnramOutside D.K L.U S → L.Splits Q →
  (∀ q ∈ Q, toCl _ S q.φK = 1) → (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) →
  ∀ d, (θ s b).IsKurihara S (fun q : Q => q.1.toMarked) ((Iwasawa.proj U).toRingHom.comp (Iwasawa.mapCoeff _ (algebraMap _ ((boundaryRingReduction X).O ⊥)))) d →
  ∃ c, ∀ J, d J = c * ∑ g, algebraMap ((boundaryRingReduction X).O ⊥) _ (algebraMap _ _ (F.blk L Q s J g)) * R.Divides.eta ((boundaryRingReduction X).O ⊥) b U (L.lift g)

namespace BundleSplitting
open R.Divides Iwasawa

theorem bottom (ac : B.IsAnticyclotomic₂) (h : B.Sufficient (Rep.under x) Q) : Bottom X B Q (Rep.under x) :=
  ⟨ac, .inr fun w m => Rep.General.harmless (D.R_ell w m) (D.R_good m) (D.R_deep w m) x, h⟩

theorem pow_exp (g : L.Gal) : g ^ expOf 1 L = g := by
  obtain ⟨k, h, o, d, -⟩ := R.Relabel.exp_spec ⟨1, 1, 1⟩ L
  refine (pow_eq_pow_of_modEq (a := expOf 1 L) (b := 1) ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.2 ((Fact.out : p.Prime).odd_of_ne_two D.p_ne_two).pow)).1
    ⟨Nat.odd_iff.1 o, Nat.modEq_iff_dvd.2 ?_⟩) (h g)).trans (pow_one g)
  rw [Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]; simpa [expOf] using d

theorem minors {O K : Type} [CommRing O] [IsLocalRing O] [PComplete p O] [Field K] {f : O →+* K} (inj : Injective f) {S} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
    {U : OpenSubgroup (Cl D.K.toSubgroup S)} (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {W} {J : Finset ((⊤ : D.Layer).Places Q)}
    {P : Matrix (L.Places Q ⊕ L.Places Q) (L.Places Q) O} (one : ∀ i j, P (sel {z | under le_top z ∈ J} i) j = if i = j then 1 else 0)
    (mem : ∀ j, (P · j) ∈ lattice f W) (st : ∀ g, ∀ v ∈ W, v ∘ two (galMulPlaces g) ∈ W) (iso : ∀ v ∈ W, ∀ v' ∈ W, Charts.form (cPl L Q) v v' = 0)
    {n : Finset Q → L.Gal → O} (hb : ∀ (A : Type) [CommRing A] (g : K →+* A) η, HasBlock 1 (fun J g => f (n J g)) W g η)
    {M : Matrix Q _ O} (hM : ∀ v ∈ lattice f W, M.mulVec v = 0) (b I I') :
    (∑ g, algebraMap O _ (n I g) * eta O b U (L.lift g)) * R.Divides.minor b U M I' = (∑ g, algebraMap O _ (n I' g) * eta O b U (L.lift g)) * R.Divides.minor b U M I := by
  have : IsLocalRing (Level O U) := .of_surjective' (proj U).toRingHom (proj_surjective U)
  have : CharP (ResidueField (Level O U)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : Level O U)).2 fun u =>
    PComplete.mem_maximalIdeal p O (by simpa only [map_natCast] using u.map (MonoidAlgebra.lift O O _ 1)))
  obtain ⟨η, hη, red⟩ : ∃ η : L.Gal →* Level O U, (∀ g, eta O b U (L.lift g) = η g) ∧ ∀ g, residue _ (η g) = sg _ (cond b L.ωGal 1) g := by
    obtain ⟨η, hη⟩ : ∃ η : L.Gal →* (Level O U)ˣ, ∀ g, η (L.toGal g) = levelChar O U (toCl _ S g) :=
      ⟨QuotientGroup.lift L.sub ((levelChar O U).comp (toCl _ S).toMonoidHom) fun g hg => levelChar_eq_one U (hU g hg), fun _ => rfl⟩
    refine ⟨(Units.coeHom _).comp η * sg _ (cond b L.ωGal 1), fun g => ?_, fun g => ?_⟩
    · conv_rhs => rw [← L.toGal_lift g]
      generalize L.lift g = g
      cases b <;> simp [sg, eta_apply, hη]
    obtain ⟨k, hk⟩ := Cl.exists_pow_mem U
    have : residue _ (η g).1 = 1 := (map_eq_one_iff _ (iterateFrobenius _ p k).injective).1 (by
      rw [iterateFrobenius_def, ← map_pow, ← Units.val_pow_eq_pow_val, ← L.toGal_lift g, hη, ← map_pow, levelChar_eq_one U (hk _)]; rfl)
    simp [sg, this]
  obtain ⟨a, y, ne⟩ := BundleSplitting.exists_minor (k := ResidueField (Level O U)) (Ring.two_ne_zero (by rw [ringChar.eq _ p]; exact D.p_ne_two)) (ω := L.ωGal) (c := L.cGal)
    (J := {z | under le_top z ∈ J}) (F := P.map ((residue _).comp (algebraMap O (Level O U))))
    (fun e => by rcases Int.units_eq_one_or e with rfl | rfl; exacts [⟨1, map_one _⟩, ⟨L.toGal ⟨_, D.σ_mem_K⟩, D.ω_σ⟩]) (fun g => by simp)
    (L.toGal_surjective.forall.2 fun g => show D.ω (D.c * g * D.c⁻¹) = D.ω g by simp)
    (fun q => L.toGal_surjective.forall₂.2 fun g h (e : D.ω g = D.ω h) => by
      have : Layer.res le_top (L.toGal g) = Layer.res le_top (L.toGal h) := QuotientGroup.eq.2 (D.mem_Kω.2 ⟨(g⁻¹ * h).2, by simp [e]⟩)
      simp only [Finset.mem_filter_univ, Prod.map_apply, this])
    (fun i j => by rw [Matrix.map_apply, one, apply_ite (DFunLike.coe _), map_one, map_zero]) (fun i j g => by
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      refine (congrArg _ ((map_eq_zero_iff f inj).1 (.trans ?_ (iso (f ∘ _) (mem i) _ (st g (f ∘ _) (mem j)))))).trans (map_zero _)
      rw [Charts.form, map_sum, Fintype.sum_sum_type, Finset.sum_add_distrib, add_comm]
      exact congrArg₂ _ (Fintype.sum_bijective _ cPl_invol.bijective _ _ fun z => by rw [cPl_invol, map_mul]; rfl) (Finset.sum_congr rfl fun _ _ => map_mul ..)) b
  obtain ⟨c, hc⟩ := exists_complementaryMinor (X := rowBlock (algebraMap O _) η M) (P := (blk η (P.map (algebraMap O _))).submatrix id y) (a := a)
    (Matrix.ext fun i j => conv η (fun k => algebraMap O _ (M i k)) (fun k => algebraMap O _ (P k (y j))) fun g => by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrFun (hM ((P · (y j)) ∘ two (galMulPlaces g)) (st g _ (mem _))) i)).trans (map_zero _))
    ((residue_ne_zero_iff_isUnit _).1 (by simp only [Matrix.submatrix, TorusRestriction.map_pluck, blk, Matrix.of_apply, map_sum, map_mul, red]; exact ne))
  simp only [R.Divides.minor, hη, hc]
  rw [mul_comm, mul_assoc, eq_comm, mul_comm, mul_assoc]
  obtain ⟨φ, φi, e⟩ : ∃ φ : Level O U →+* Level K U, Injective φ ∧ ∀ a, φ (algebraMap O _ a) = algebraMap K _ (f a) :=
    ⟨MonoidAlgebra.mapRingHom _ f, MonoidAlgebra.map_injective f.toAddMonoidHom inj, by simp⟩
  refine congrArg _ (φi ?_)
  simp only [Matrix.submatrix, map_mul, TorusRestriction.map_pluck, blk, Matrix.of_apply, map_sum, Matrix.map_apply, e]
  have := hb _ (algebraMap K _) (φ.toMonoidHom.comp η) _ (fun j => mem (y j)) I I'
  simp only [← map_pow, pow_exp] at this
  exact this

end BundleSplitting

namespace BoundaryRingData
variable (C : BoundaryRingData F)

def lag (t : Bool) := C.modules (C.i.comp C.o') (fun L Q => space (C.wK L Q t)) (fun h g _ => (C.good h).stable t g) fun le h => (C.good h).pull t _ le ((C.good h).ne t)

theorem lag_mod_eq_lattice (h : Case X L Q) (t) : (C.lag t).mod L Q = lattice (C.i.comp C.o') (space (C.wK L Q t)) := if_pos h.suff

theorem chartAt {J} (u : IsPrincipalChart F B Q x J) (h : Bottom X B Q (Rep.under x)) (s : Q ⊆ Q') (k : X.SafeAt L Q' (Rep.under x))
    (m : L ∈ R.Cube.layers B Q' (R.Cube.harmlessSet (Rep.under x))) {g} (hg : C.fx x = (C.i.comp C.o').comp g) (t) :
    (C.lag t).family.ChartAt g L Q Q' (amb (Sum.elim (· ∉ J t) (· ∈ J t))) := by
  have cs := h.case k.1 (k.2.subset s)
  apply chartAt_of _ m.1 s k.1 k.2 <;> rw [C.lag_mod_eq_lattice (cs.mono s k.2)]
  · obtain ⟨M, fr⟩ := C.exists_frame (C.principalChart_image_of_subset (C.principalChart_of_mem_layers u h k.1 (R.Layers.mem_layers_subset m s)) s k)
      ⟨h.1, h.2, h.3.mono s (k.2.mono m.1) k.simple⟩ m (cs.mono s k.2) t
    refine (congrArg (HasChart _ _) ?_).mp ((hg ▸ fr.hasChart).lattice (g := C.i.comp C.o') (f := g) (C.i_inj.comp C.o'_inj))
    have e (z : L.Places Q') : z ∈ Finset.image (placesInclusion s) {z | under m.1 z ∈ J t} ↔ ∃ h : z.1.1 ∈ Q, (⟨_, h⟩, B.toGal (L.lift z.2)) ∈ J t := by
      simp only [toGal_lift_of_le m.1, Finset.mem_image, Finset.mem_filter_univ]
      exact ⟨fun ⟨y, h, e⟩ => e ▸ ⟨y.1.2, h⟩, fun ⟨h, k⟩ => ⟨(⟨_, h⟩, z.2), k, rfl⟩⟩
    ext (z | z); exacts [(e z).not.trans not_exists, e z]
  · rw [C.lag_mod_eq_lattice cs]
    exact fun v hv z => C.drop cs s k.2 t (C.i.comp C.o' ∘ v) hv fun i n => by simp [z i n]

theorem mem_mod (k : Case X L Q) {b v} : v ∈ (C.mod b).mod L Q ↔ Rep.toBoundaryRing X ∘ v ∈ lattice (C.i.comp C.o') (flag (C.wK L Q) b) := by
  rw [C.mod_eq k, C.o_eq]; rfl

theorem span_eq (k : Case X L Q) (b) : Submodule.span _ ((Rep.toBoundaryRing X ∘ ·) '' (C.mod b).mod L Q) = lattice (C.i.comp C.o') (flag (C.wK L Q) b) := by
  have le := Submodule.span_le.2 (Set.image_subset_iff.2 fun v => (C.mem_mod (b := b) (v := v) k).1 : (Rep.toBoundaryRing X ∘ ·) '' (C.mod b).mod L Q ⊆ lattice (C.i.comp C.o') (flag (C.wK L Q) b))
  refine le.antisymm fun v hv => ?_
  have bt := Bottom.bot Layer.isAnticyclotomic_top k.suff
  obtain ⟨Z, u⟩ := C.exists_unit bt
  have ch := u.chart_up bt subset_rfl (.bot k.1 k.2) (R.Cube.mem_layers_bot.2 ⟨le_top, k.2⟩) b
  choose c m e using fun i => ch.surj (Pi.single i 1)
  have s : ∑ i, v i • (Rep.toBoundaryRing X ∘ c i) ∈ Submodule.span ((boundaryRingReduction X).O ⊥) ((Rep.toBoundaryRing X ∘ ·) '' (C.mod b).mod L Q) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c i, by rw [C.mod_eq k, ← C.f_bot]; exact m i, rfl⟩)
  have z := ch.inj _ (sub_mem (mem_lattice.1 (le s)) (mem_lattice.1 hv)) fun j z => sub_eq_zero.2 (congrArg (C.i.comp C.o') (by simp [e _ j z, Pi.single_apply]))
  rwa [Injective.comp_left (g := C.i.comp C.o') (C.i_inj.comp C.o'_inj) (sub_eq_zero.1 z)] at s

def split (sys : ∀ s b, Rep.IsSys X b (θ s b)) (tie : F.KuriharaProportionalAtGaussPoint θ) : Rep.Split C.sel θ where
  isSys := sys
  mod := C.lag
  atlas t {B Q} x k ac suf := by
    obtain ⟨J, u⟩ := C.exists_principal_chart (bottom ac suf)
    refine ⟨amb (Sum.elim (· ∉ J t) (· ∈ J t)), ⟨ac, shape_sub_amb _, (C.lag t).family_mono, (C.lag t).family_eq_bot,
      fun s le sp sf => C.chartAt u.bot ?_ s ?_ ?_ C.fx_bot_eq_comp t, fun s sim m sf => C.chartAt u (bottom ac suf) s ⟨sf, m.2.1, k.inU, sim⟩ m rfl t⟩,
      fun _ _ => not_exists.symm⟩ <;> rw [Rep.under_bot]
    exacts [.bot ac suf, .bot sf sp, R.Cube.mem_layers_bot.2 ⟨le, sp⟩]
  iso := by
    intro t Q suf v hv v' hv'
    have k := (Bottom.bot (X := X) Layer.isAnticyclotomic_top suf).self
    rw [C.lag_mod_eq_lattice k] at hv hv'
    exact (map_eq_zero_iff (C.i.comp C.o') (C.i_inj.comp C.o'_inj)).1
      (.trans (by simp only [Charts.form, map_sum, map_add, map_mul, cPl, Prod.map, cGal_top]; rfl) ((C.good k).iso t _ (mem_lattice.1 hv) _ (mem_lattice.1 hv')))
  between t {L Q} sf sp suf := by
    have k : Case X L Q := ⟨sf, sp, suf⟩
    rw [C.lag_mod_eq_lattice k]
    exact ⟨fun v m => ((C.mem_mod (b := false) k).1 m).elim fun a b => by cases t; exacts [b, a],
      le_trans (Submodule.comap_mono (by cases t; exacts [le_sup_right, le_sup_left])) (C.span_eq k true).ge⟩
  sup x ac suf v m := by
    have h := bottom ac suf
    simp only [C.lag_mod_eq_lattice h.self]
    exact C.exists_sum h (v := v) ((C.span_eq h.self true).le m)
  minors lam t b {S} _ lg cs {L Q U} sf ab un sp suf cl hU d kurihara₂ M hM I I' := by
    obtain ⟨c, hc⟩ := tie t b lg cs sf ab un sp cl hU d kurihara₂
    have k : Case X L Q := ⟨sf, sp, suf⟩
    have bt : Bottom X ⊤ Q (Rep.under ⊥) := by rw [Rep.under_bot]; exact .bot Layer.isAnticyclotomic_top suf
    obtain ⟨J, u⟩ := C.exists_principal_chart bt
    have m : L ∈ R.Cube.layers ⊤ Q (R.Cube.harmlessSet (Rep.under (X := X) ⊥)) := by rw [Rep.under_bot]; exact R.Cube.mem_layers_bot.2 ⟨le_top, sp⟩
    obtain ⟨P, fr⟩ := C.exists_frame (C.principalChart_of_mem_layers u bt sf m) bt m k t
    have := open ArtinSoluble.R ArtinSoluble.R.Divides ArtinSoluble.R.Slice in pComplete_O (boundaryRingReduction X) ⊥ (Rep.boundarySite (R.Slice.SafeAt.bot (X := X) sf sp).site).dvd
    rw [hc, hc, mul_assoc, mul_assoc]
    rw [C.lag_mod_eq_lattice k, ← C.fx_bot_eq_comp] at hM
    refine congrArg _ (BundleSplitting.minors C.fx_injective hU fr.one fr.mem (fun g _ => (C.good k).stable t g) ((C.good k).iso t)
      (n := fun J g => algebraMap _ _ (F.blk L Q t J g)) (fun A _ g η => ?_) hM b I I')
    have := (C.solves sf sp).hasBlock C.i_inj C.i ab t g η
    rw [C.j_lam.symm.trans lam, C.F_eq] at this
    rwa [C.fx_bot_eq_comp]

end BoundaryRingData

theorem Imports.split (I : Imports F) (sys : ∀ s b, Rep.IsSys X b (θ s b)) (tie : F.KuriharaProportionalAtGaussPoint θ) : ∃ Y : Rep.SelmerModules X, Nonempty (Rep.Split Y θ) :=
  let ⟨C⟩ := I.rimData; ⟨_, ⟨C.split sys tie⟩⟩

end ArtinSoluble.L.LagrangianBundles
