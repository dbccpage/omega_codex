import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RestrictionToFace
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndProducts
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp
theorem isLine_of_simple {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {J} (a : MC.Simple 𝔣 𝔫 J) : 𝔣.IsLine 𝔫 J := by
  have := a.prime
  obtain ⟨e, val, on, w⟩ := a.on (k := FractionRing (𝕋 (OO W) D.K n ⧸ J)) (g := gen J)
    ((RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans Ideal.mk_ker)
  have su (T) (m : T ∈ e.support) : T ∈ 𝔣.polys ∅ := by
    refine (Submonoid.closure_le (S := (𝔣.polys (𝔫 := 𝔫) ∅).toSubmonoid)).2 ?_ (w T m)
    exact fun T ⟨v, _, _, h⟩ => Subring.subset_closure (.inr (.inl ⟨v, h⟩))
  exact ⟨this, a.char, e, su, by rwa [show 𝔣.theta J = val from ThetaCoefficients.unique on su (Classical.epsilon_spec ⟨_, on.has⟩)]⟩

variable (𝔱) in
theorem TowerConstituents.ready (y : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, Ready 𝔱 A 𝔶 S := by
  filter_upwards [y.2, high_le (far_isLevel (A := A)), high_le y.1.eventually_isUnobstructed, show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _), y.1.unram] with S s l U L un
  exact ⟨y.1, l.1, L, U, isLine_of_simple (s _ _), un⟩

variable (𝔷) in
theorem ZetaOperatorFamily.isStep' (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∀ (u : 𝔷.Units n S) d, IsUnits u C 𝔶 b → IsBd u C b d → (𝔷.zetaAlphabet true S).Cancels C d b → (𝔷.zetaAlphabet true S).IsStep 𝔶 C d b := by
  obtain ⟨l, l', -⟩ := cut_le C
  filter_upwards [eventually_all.2 fun o => eventually_imp_distrib_left.2 (𝔷.toFace (b := b) (o := o) e y y'), TowerConstituents.ready 𝔱 y', TowerConstituents.ready 𝔱 (y _ _ l), TowerConstituents.ready 𝔱 (y _ _ l'),
    high_le (y'.1.summand_locus l), high_le (y'.1.summand_locus l')] with S tf r r₁ r₂ s₁ s₂ u d hu bd can
  have bs (o) (ho : bif o then C.first = true else b + 2 * D.b ≤ C.k) : (𝔷.zetaAlphabet true S).BlockStep 𝔶 C d o b := fun 𝔰 𝔵 c w k =>
    (tf o ho u d 𝔰 𝔵 hu bd c w k).imp fun t h => h.imp_right fun h M oc l z => by
      obtain ⟨ν, s, f, on⟩ := h M oc l z
      exact TowerConstituents.onEnd e (TowerConstituents.deep r) r.large bd can (hu.face s) (by cases o; exacts [.inr ho, .inl rfl]) oc on
  have a : Cond.At { zero := {C.edge} } 𝔶 := r.unob.at_of_std (TowerConstituents.std_zero _)
  exact ⟨fun x N => TowerConstituents.prod_eq e r r₁ r₂ hu bd
    ((TowerConstituents.sheet_le r₁ (r₁.unob.at_of_std (TowerConstituents.std_zero _))).trans (s₁ _ a rfl fun _ l m => TowerConstituents.ends_edge C l (.inl m)).ge)
    ((TowerConstituents.sheet_le r₂ (r₂.unob.at_of_std (TowerConstituents.std_zero _))).trans (s₂ _ a rfl fun _ l m => TowerConstituents.ends_edge C l (.inr m)).ge) N, can, bs true, bs false⟩

variable (𝔷) in
theorem ZetaOperatorFamily.isStep (e : C.k' = 0) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∃ d, (𝔷.zetaAlphabet true S).IsStep 𝔶 C d b := by
  filter_upwards [𝔷.isStep' e y y' b, 𝔷.exists_units C y y' b, TowerConstituents.ready 𝔱 y'] with S st ⟨u, hu⟩ r
  exact (exists_bd u (TowerConstituents.deep r) r.large e b).imp fun d h => st u d hu h.1 h.2.1

end ArtinAllFields.EF.RankInduction₂.Purity₃
