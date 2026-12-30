import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.UniformOverconvergence.JetValue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.LimitCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.OneForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.LimitAndDivision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂
open Ultra (HasLim)
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem exists_comb {R R' I : Type} [CommRing R] [CommRing R'] [IsLocalRing R'] [Fintype I] (f : R →+* R') {ι : R' →+* ℂ_[p]} (h : IsPoint ι) {ι₀}
    (e : ι.comp f = ι₀) (s : I → R') {b : I → ℕ → Iwasawa R G} (mem : ∀ l k, b l k ∈ I₀ R E ^ k) :
    ∃ β : ℕ → Iwasawa R' G, (∀ k, β k ∈ I₀ _ E ^ k) ∧ ∀ c m χ, term E c m χ ι β = fun k => ∑ l, ι (s l) * term E c m χ ι₀ (b l) k := by
  refine ⟨fun k => ∑ l, algebraMap R' _ (s l) * Iwasawa.mapCoeff G f (b l k),
    fun k => sum_mem fun l _ => Ideal.mul_mem_left _ _ ((I₀_map E f).le (Ideal.mem_map_of_mem _ (mem l k))), fun c m χ => funext fun k => ?_⟩
  rw [term, ← h.evHom_apply]
  simp only [map_sum, map_mul]
  simp only [h.evHom_apply, ev_algebraMap (p := p), ev_mapCoeff (p := p), e, term, Finset.smul_sum, mul_smul_comm]

theorem ev_aeval {R : Type} [CommRing R] [IsLocalRing R] {ι : R →+* Ultra ℂ_[p]} (h : IsPoint ι) (Q : Polynomial R) (g) (χ : Chars G ℂ_[p]) :
    ev ι (Polynomial.aeval (Iwasawa.of R g) Q) χ = Q.eval₂ ι (algebraMap ℂ_[p] _ (χ g)) :=
  (Q.hom_eval₂ _ (h.evHom χ) _).trans (congrArg₂ (Q.eval₂ · ·) (RingHom.ext fun a => ev_algebraMap (p := p) ι a χ) (ev_of (p := p) ι g χ))

theorem pairing {C₀ : Coef p} {J A : Type} [Finite J] {c : ℕ} {a : J → A → E.𝔸 C₀.Br} (h : ∀ j, Bdry.Null c (a j)) :
    ∃ c' m, 0 < c' ∧ ∃ U ∈ E.near ℂ_[p], ∀ C ≥ C₀, ∀ (I : Type) [Fintype I] (j : I → J) (g : I → G) (x : I → A → C.Br),
      ∃ b : ℕ → Iwasawa C.Br G, (∀ k, b k ∈ I₀ _ E ^ k) ∧
        ∀ χ ∈ U, HasSum (term E c' m χ C.Br.subtype b) (∑ i, (χ (g i)).val * ∑' α, (x i α).1 * E.val C₀.Br.subtype (a (j i) α) χ) := by
  obtain ⟨c₁, m₁, U, near, pair⟩ := Op.exists_pairing E C₀ h
  obtain ⟨c', m, c0, re⟩ := regroup (T := E.T C₀.Br) (le_radical E) c₁ m₁
  refine ⟨c', m, c0, _, inter_mem near ((E.eventually_conv C₀.isPoint_unramifiedCompositumRing c).and (E.eventually_conv C₀.isPoint_unramifiedCompositumRing c')), fun C le I _ j g x => ?_⟩
  obtain ⟨_, _, s, gen⟩ := C.exists_gens
  choose w hw using fun i α => gen _ (x i α).2
  choose Θ o val using fun l => pair I j g fun i α => ⟨_, Coef.Wr_le_unramifiedCompositumRing (w i α l).2⟩
  choose b ex mem using fun l => re _ (o l)
  obtain ⟨β, mem, e⟩ := exists_comb (Coef.inclusionBreveRing le) C.isPoint_unramifiedCompositumRing (ι₀ := C₀.Br.subtype) rfl (fun l => ⟨_, Coef.Oc_le_Br (s l).2⟩) mem
  refine ⟨β, mem, fun χ ⟨u, k, k'⟩ => ?_⟩
  have z (j) : Tendsto (fun α => E.val C₀.Br.subtype (a j α) χ) cofinite (𝓝 0) := by
    have := Bdry.Conv.tendsto k (Bdry.over_zero (m := 0)) (show Bdry.Tends c (a j) cofinite 0 from fun n => by simpa only [sub_zero] using (h j).null n)
    rwa [Bdry.Conv.val_zero k] at this
  have S (l) : HasSum (term E c' m χ C₀.Br.subtype (b l)) (E.val C₀.Br.subtype (Θ l) χ) := Bdry.Conv.hasSum k' (ex l)
  rw [e]
  refine (congrArg (HasSum _ ·) ?_).mp (hasSum_sum fun l _ => (S l).mul_left (s l).1)
  simp only [val _ χ u, Finset.mul_sum, ← hw, Finset.sum_mul, mul_right_comm _ (s _).1]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Summable.tsum_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun l _ => by rw [tsum_mul_right]; ring
  exact fun l _ => (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (isBoundedUnder_le_mul_tendsto_zero (f := fun α => (w i α l).1)
    (isBoundedUnder_of ⟨1, fun α => norm_Br_le_one (C := C) ⟨_, Coef.Wr_le_unramifiedCompositumRing (w i α l).2⟩⟩) (z (j i)))).mul_right _

variable {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S S₀ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)]
  {π : ℕ → Z.Form} {C : Coef p} {ν : Ch L}

def Expands (V : Values B W) (s : Bool) (c m : ℕ) (P : ℕ → Chars (Cl L.toSubgroup S) ℂ_[p] → Prop) (st : ℕ → Stage B ν S) (π : ℕ → Z.Form)
    (bs : ℕ → ℕ → Iwasawa C.Br (Cl L.toSubgroup S)) : Prop := (∀ j k, bs j k ∈ I₀ _ (edge B L S) ^ k) ∧
  ∀ᶠ j in NatHyperfilter, ∀ n δ, P n δ → ∀ (z : Roots p ℂ_[p]) χ, (edge B L S).θ z n * δ = χ → (st j).Adm W s χ →
    HasSum (term (edge B L S) c m χ C.Br.subtype (bs j)) ((st j).target V s (π j) n χ)

theorem Expands.isSeries {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    {V : Values B W} {s c m P} {st : ℕ → Stage B ν S} {y : Pt p Λ} {bs} (h : Expands (C := y.C) V s c m P st π bs) (far : (edge B L S).Far P)
    (ap : Fam.Approx W st S₀) (hV : V.Laws) (hν : IsFix ν) (hπ : IsLim B W L π S₀ y.C) {Q : Polynomial Λ} (h0 : Q.coeff 0 = 1)
    (aux : ∀ χ, HasLim (fun m => (st m).aux (π m) χ) (Q.eval₂ y.x (algebraMap ℂ_[p] _ (χ (edge B L S).γ)))) {Θ} (th : V.IsTheta y.x π ν S s Θ) :
    ∃ b, IsSeries c m bs b (Edge.spec _ y.f (eul _ Q (edge B L S).γ * Θ)) := by
  obtain ⟨b, F, ser⟩ := exists_series c m h.1
  choose Θs ex using fun j => Bdry.exists_hasExp (T := (edge B L S).T y.C.Br) c m fun k => Ideal.pow_right_mono (I₀_le _) k (h.1 j k)
  have l : IsLimit _ Θs F := ⟨c, m, bs, b, ser.exp, .of_forall ex, ser.lim⟩
  replace h0 : (Q.map y.f).coeff 0 = 1 := by rw [Polynomial.coeff_map, h0, map_one]
  obtain ⟨Θ', e⟩ := (isUnit_eul (E := edge B L S) h0).dvd (a := F)
  rw [← Edge.spec_id _ F, e] at l
  have t₁ := ap.isTheta (s := s) hV.isU hν ⟨y.C, .id _⟩ hπ h0 (fun χ => by rw [Polynomial.eval₂_map]; exact aux χ) l
    (far.and (far_of_near (Edge.eventually_conv _ y.C.isPoint_unramifiedCompositumRing c)))
    (h.2.mono fun j k n δ h z adm => (Bdry.Conv.hasSum (h.2 z) (ex j)).unique (k n δ h.1 z _ rfl adm))
  have o := ((Pt.mk y.C (.id _)).overAt_spec y.f).2 th.overAt
  have t₂ : V.IsTheta _ π ν S s _ := ⟨o, (th.val.and (far_of_near (((Pt.mk y.C (.id _)).valAt_eq o).and (y.valAt_eq th.overAt)))).mono fun n δ _ k z => by
    rw [(k.2 z).1, Edge.spec_id, ← (k.2 z).2]; exact k.1 z⟩
  have := (Pt.eqAt_iff _).1 (NormRelations.theta_unique hV hν hπ t₂ t₁)
  rw [Edge.spec_id, Edge.spec_id] at this
  exact ⟨b, by rwa [RingHom.map_mul, spec_eul, this, ← e]⟩

end ArtinSoluble.L.Multivectors.UniformOverconvergence
