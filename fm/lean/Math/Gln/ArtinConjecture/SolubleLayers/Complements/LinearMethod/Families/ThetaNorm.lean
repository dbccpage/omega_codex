import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Lifts
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Ultra Topology Pointwise
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p}
  [B.Over L.toSubgroup] {S T S₀ U : Set (Place p)} [hS : Fact (IsLevel L.toSubgroup S)] [hT : Fact (IsLevel L.toSubgroup T)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν χ : Ch L}
  {Θ Θ' : (edge B L S).𝔸 A} {F : (edge B L T).𝔸 A} {w : Place p} {φ : L.toSubgroup} {P : Polynomial A} {Q : Polynomial (Ultra ℂ_[p])}
  {π π' : ℕ → Form} {C : Coef p} {t : Bool} {x : A →+* Ultra ℂ_[p]}

theorem isTwist_H {π π' : Form} {χ k} (h : π.IsTwist B.ι χ π') (hk : HasWt B π.G χ k) (hG : π.G ≤ B.E) {v : QPlace} (hv : v.char ≠ p)
    (u : ∀ i ∈ π.G, i ∈ v.I → χ i = 1) {φ} (hφ : Z.IsFrob π.G v φ) : π'.H B.ι v = (π.H B.ι v).comp (.C (χ φ) * .X) := by
  obtain ⟨-, ν, -, -, e⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 hk
  obtain ⟨z, hz⟩ := (IsIso.out (B := B) (χ φ)).2 ⟨ν φ, (e φ hφ.1).symm⟩
  obtain ⟨_, _, -, -, c⟩ := Partner.cuspForm_hypothesis_holds Partner.locWell p B.toZ IsIso.out π v hG hv
  simp [Form.H, (c χ _ φ z h u hφ hz).1, Polynomial.map_comp, hz]

theorem lim_twist (hπ : IsLim B W L π S₀ C) {π₁ : ℕ → Form} {χ' k} (l : IsLift B χ χ' k)
    (tw : ∀ᶠ m in NatHyperfilter, (π₁ m).G = (π m).G ∧ (π₁ m).IsTwist B.ι (χ' m) (π' m)) (hU : IsLevel L.toSubgroup U) (hw : w ∉ U)
    (u : Z.UnrOut U χ) (hφ : w.IsFrob L φ) {v} (hv : Place.ofSeq p v ∈ w.prime L)
    (h : ∀ i, HasLim (fun m => ((π₁ m).H B.ι (v m)).coeff i) (Q.coeff i)) (i) :
    HasLim (fun m => ((π' m).H B.ι (v m)).coeff i) ((Q.comp (.C (algebraMap ℂ_[p] _ (χ φ)) * .X)).coeff i) := by
  obtain ⟨U', s⟩ := hπ.field.exists_setSeq hU.1
  obtain ⟨f, hf, fr⟩ := hπ.field.exists_frob v
  obtain ⟨g, hg, e⟩ := hv
  have nm : Place.ofSeq p v ∉ U := by rwa [← e, hU.stable.smul_mem_iff hg]
  have := u.frob_eq nm (φ := ⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹) (ψ := ⟨_, fr.1⟩) (e ▸ hφ.smul hg) fr
  rw [map_mul χ, mul_comm (χ _), ← map_mul, inv_mul_cancel_left] at this
  rw [Polynomial.comp_C_mul_X_coeff, this]
  refine ((h i).mul ((hasLim_of (l.lim f fr.1)).pow i)).congr ?_
  filter_upwards [tw, hf, hπ.basic, l.alg _ hπ.field, l.isChar hπ.field s hU.pPlaces_subset u, (s.not_mem v).1 nm,
    isLev_seq hU hπ.field s] with m ⟨e, tw⟩ hf b wt ch nm lv
  rw [isTwist_H tw (e ▸ wt) (e ▸ b.le_E) (mt (lv.2 _) nm) (e ▸ ch.unr _ nm) (e ▸ hf), Polynomial.comp_C_mul_X_coeff]

theorem basic_twist (hπ : IsLim B W L π S₀ C) {ν'} (l : IsLift B ν ν' 0) : ∀ᶠ m in NatHyperfilter, IsBasic B W (twist B (π m) (ν' m)) := by
  filter_upwards [hπ.basic, l.alg _ hπ.field] with m b a
  have e := (isTwist_twist b.le_E a).field
  exact ⟨e ▸ b.le_E, e ▸ b.le_E₀, (twist_N b.le_E a).trans b.rank, by simp [twist_wt b.le_E a, b.wt]⟩

theorem lValue_insert_prime_eq_eulerFactor_mul (hπ : IsLim B W L π S₀ C) (hQ : EulerLim B π ν w Q) (hw : w ∉ T) (u : Z.UnrOut T χ) (hφ : w.IsFrob L φ)
    (c : IsCrit B W t (ν * χ)) {per a b} (ha : HasL B π per T (ν * χ) a) (hb : HasL B π per U (ν * χ) b) (eU : U = T ∪ w.prime L) :
    b = Q.eval (algebraMap ℂ_[p] _ (χ φ)) * a := by
  obtain ⟨ν', v, n, hv, hQ⟩ := hQ
  obtain ⟨χ', k, l, c⟩ : IsCrit B W t χ := c.elim fun χ' ⟨k, l, c⟩ => ⟨ν'⁻¹ * χ', k, by simpa using (n.zpow (-1)).mul l, c⟩
  have nl := n.mul l
  rw [zero_add] at nl
  have lim := lim_twist hπ (π₁ := fun m => twist B (π m) (ν' m)) (π' := fun m => twist B (π m) ((ν' * χ') m)) l (by
    filter_upwards [hπ.basic, n.alg _ hπ.field, l.alg _ hπ.field] with m b n l
    exact ⟨(isTwist_twist b.le_E n).field, twist_twist b.le_E n l⟩) hT.1 hw u hφ hv hQ
  have deg : ∀ᶠ m in NatHyperfilter, ((twist B (π m) ((ν' * χ') m)).H B.ι (v m)).natDegree ≤ W.N := by
    filter_upwards [hπ.basic, nl.alg _ hπ.field] with m b a
    rw [← b.rank, ← twist_N b.le_E a]; exact Polynomial.natDegree_map_le.trans (Partner.locWell.2.1 _ _)
  have hd := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => (lim i).unique <|
    HasLim.zero.congr <| deg.mono fun m e => (Polynomial.coeff_eq_zero_of_natDegree_lt (e.trans_lt hi)).symm
  have e := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) 1
  simp only [Polynomial.eval_comp, Polynomial.eval_C_mul, Polynomial.eval_X, one_pow, mul_one] at e
  obtain ⟨T', s⟩ := hπ.field.exists_setSeq hT.1.1
  rw [eU, ← Place.prime_eq_of_mem hv] at hb
  rw [e]
  refine (hb _ _ _ nl (s.union (hπ.field.prime v))).unique (((HasLim.sum _ fun i _ => lim i).mul (ha _ _ _ nl s)).congr ?_)
  obtain ⟨g, hg, e⟩ := hv
  filter_upwards [deg, hπ.basic, nl.alg _ hπ.field, isLev_seq hT.1 hπ.field s,
    (s.not_mem v).1 (by rwa [← e, hT.1.stable.smul_mem_iff hg])] with m d b a lv nm
  simp only [normalizedLValue_insert b a c lv nm, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le d), one_pow, mul_one]

theorem theta_conj (hπ : IsLim B W L π S₀ C) (e : ∀ᶠ m in NatHyperfilter, (π m).IsConj 1 (π' m)) (h : V.IsTheta x π' ν S t Θ) : V.IsTheta x π ν S t Θ := by
  suffices ∀ n (χ : Ch L) a, V.IsVal π' t S n χ a → V.IsVal π t S n χ a from ⟨h.1, h.2.mono fun n δ _ k z => this _ _ _ (k z)⟩
  intro n χ a h c χ' k S' l s
  rw [← hπ.cen_congr e]
  refine (h c χ' k S' l s).congr ?_
  obtain ⟨_, _, l', c⟩ := c
  filter_upwards [e, hπ.basic, l.alg _ hπ.field, isLev_seq hS.1 hπ.field s] with m e b a lv
  rw [← normalizedLValue_conj (ψ := χ' m) b a ((l'.unique l hπ.field).1 ▸ c) lv e (by simp), one_smul]

variable (hV : V.Laws) (hν : IsFix ν)
include hV hν

variable (T t) in
theorem exists_theta (X : Forms B W L A) (hx : x ∈ X.pts) :
    ∃ (y : Pt p A) (F : _), y.x = x ∧ IsLim B W L (X.π x) X.S₀ y.C ∧ V.IsTheta (taut y.C).x (X.π x) ν T t F := by
  obtain ⟨y, e, l⟩ := X.lim x hx
  obtain ⟨C, le, h⟩ := ((eventually_ge_atTop y.C).and (exists_coef hν.fin)).exists
  have l := l.mono l.level le_rfl le
  exact ⟨y.up le, _, e, l, (hV.hasΘ_lim (S := T) l hν h).out _ rfl t⟩

variable (hw : w ∉ T) (eS : S = T ∪ w.prime L) (hφ : w.IsFrob L φ) (le : T ⊆ S)
include hw eS hφ

theorem theta_ratio {y : Pt p A} (hπ : IsLim B W L π S₀ C) (h : V.IsTheta y.x π ν S t Θ) (k : V.IsTheta y.x π ν T t F) (hQ : EulerLim B π ν w Q) :
    OverAt _ y.x (down B le_rfl le (.id A) Θ) ∧
      ∃ δ, Ratio (edge B L T) (valAt _ y.x (down B le_rfl le (.id A) Θ)) (valAt _ y.x F) Q (toCl _ T φ) V.z δ := by
  have hom := isHom_map B (le_refl L) le
  have cl : ∀ g, Cl.map le_rfl le (toCl L.toSubgroup S g) = toCl _ T g := DFunLike.congr_fun (Z.map_comp_toCl le_rfl le)
  have etw : ∀ χ, tw ν (ContinuousMonoidHom.comp χ (Cl.map le_rfl le)) = tw ν χ := fun χ => DFunLike.ext _ _ fun g => congrArg (ν g * χ ·) (cl g)
  have far := Edge.Far.affine_θ (E := edge B L S) (z := V.z) (P := fun n χ => V.IsVal π t S n (tw ν χ) (valAt _ y.x Θ χ))
    (h.2.mono fun _ _ _ k => k V.z) 1 hom.mem <| (toCl_surjective _ _).forall.2 fun g _ =>
      (congrArg _ (cl g)).trans (show B.ellOn (toCl _ T) _ = B.ellOn (toCl _ S) _ by rw [Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply])
  obtain ⟨δ, d⟩ := exists_isCrit_scal_ne_zero T t hV hν hπ
  refine ⟨y.overAt_map (.id A) hom h.1, δ, fun ξ f => frequently_map.2 <|
    (d (far.and (k.2.and (far_of_near (y.valAt_map (.id A) hom h.1)))) ξ f).mono fun n ⟨⟨a, b, e⟩, c, ne⟩ => ne.isUnit.smul_left_cancel.1 ?_⟩
  rw [RingHom.comp_id] at e
  rw [one_mul, etw, ← e V.z] at a
  rw [← mul_smul_comm]
  exact lValue_insert_prime_eq_eulerFactor_mul hπ hQ hw (fun w h g i => (congrArg ((edge B L T).θ V.z n * (δ * ξ)) (Z.unrOut_toCl w h g i)).trans (map_one _))
    hφ (χ := ((edge B L T).θ V.z n * (δ * ξ)).comp (toCl _ T)) c (b V.z c) (a c) eS

theorem theta_norm {y : Pt p A} (hπ : IsLim B W L π S₀ C) (h : V.IsTheta y.x π ν S t Θ) (k : V.IsTheta y.x π ν T t F)
    (hP : EulerLim B π ν w (P.map y.x)) : EqAt _ y.x (down B le_rfl le (.id A) Θ) (eul _ P (toCl _ T φ) * F) := by
  obtain ⟨o, δ, r⟩ := theta_ratio hV hν hw eS hφ le hπ h k hP
  exact r.eqAt o ((over_eul y _ _).mul k.1) ((val_eul y k.1 P (toCl _ T φ)).mono fun _ a b => b.trans a.symm)

theorem theta_dvd {X : Forms B W L A} (hx : x ∈ X.pts) (h : V.IsTheta x (X.π x) ν S t Θ) (hP : EulerLim B (X.π x) ν w (P.map x * Q))
    (h0 : P.coeff 0 = 1) (inf : ¬ IsOfFinOrder (toCl _ T φ)) :
    ∃ y : Pt p A, y.x = x ∧ (edge B L T).spec y.f (eul _ P (toCl _ T φ)) ∣ (edge B L T).spec y.f (down B le_rfl le (.id A) Θ) := by
  obtain ⟨y, F, rfl, hπ, k⟩ := exists_theta T t hV hν X hx
  obtain ⟨o, δ, r⟩ := theta_ratio (Q := (P.map y.f).map (taut y.C).x * Q) hV hν hw eS hφ le hπ ((theta_spec (taut y.C) y.f).2 h) k
    (by rwa [Polynomial.map_map])
  exact pt_dvd (isHom_map B le_rfl le) y (r.dvd o k.1 (by rw [Polynomial.coeff_map, h0, map_one]) inf)

end ArtinSoluble.L.Fam.NormRelations
