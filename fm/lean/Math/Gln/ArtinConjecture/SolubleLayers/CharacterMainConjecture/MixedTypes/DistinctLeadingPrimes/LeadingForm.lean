import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DistinctLeadingPrimes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defect
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
noncomputable section
namespace ArtinSoluble.C.Mix.DistinctLeadingPrimes
open Iwasawa System Expansion Lines MatRep
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W ι : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : K.toSubgroup →* (𝕌 p)ˣ}

open PowerSeries

theorem lead_along {Δ : fr.Form T W} {f n} {l : Dir p (Cl K.toSubgroup T)} {d : _ → 𝕌 p} (h : ∀ g, Expansion.Lead n (ser f l (Δ g)) (d g)) (c) :
    Expansion.Lead n (along Δ f c l) (Gal.app d c) := by
  choose b e k using h
  refine ⟨.mk fun n => Gal.app (fun g => coeff n (b g)) c, PowerSeries.ext fun m => ?_, by simp [k]⟩
  simp only [along, e, coeff_X_pow_mul', coeff_mk]
  split_ifs <;> simp [Gal.app]

theorem lead_gm {F} (hF : IsGerms t F) (h : At t T χ) {n d} (k : ∀ l : V t K T, Expansion.Lead n (F K T χ l) (PolyFn.ev l d)) :
    Expansion.Lead n (gm t (F K T χ)) d := by
  have rep : ∀ l : V t K T, PowerSeries.map (PolyFn.ev l).toRingHom (gm t (F K T χ)) = F K T χ l :=
    Classical.epsilon_spec (p := fun d => ∀ l : V t K T, PowerSeries.map (PolyFn.ev l).toRingHom d = F K T χ l)
      ⟨.mk fun n => .mk _ (hF.poly h n), fun l => PowerSeries.ext fun n => by simp⟩
  choose b e k using k
  have := fun m l => congrArg (coeff m) ((rep l).trans (e l))
  obtain ⟨a, ha⟩ : X ^ n ∣ gm t (F K T χ) := X_pow_dvd_iff.2 fun m hm => PolyFn.ext fun l => by
    simpa [coeff_X_pow_mul', hm.not_ge] using this m l
  exact ⟨a, ha, PolyFn.ext fun l => by
    have := this n l
    rw [coeff_map, ha] at this; simpa [coeff_X_pow_mul', k] using this⟩

variable [Fintype ι] [DecidableEq ι] {Q : ι → Marked p}

variable (t K T W) in
abbrev restrictedForm (Q : ι → Marked p) (D : Finset ι → 𝕌 p) := PolyFn.pull (𝕌 p) (V t K T).subtype (formFn W K T Q D)

theorem ev_mul_self_restrictedForm (D) (l) : PolyFn.ev (l * l) (restrictedForm t K T W Q D) = 2 ^ Fintype.card ι * PolyFn.ev l (restrictedForm t K T W Q D) := by
  have := fun g : Cl K.toSubgroup T => (coord p W (𝕌 p) g).2 ((V t K T).subtype l) ((V t K T).subtype l)
  simp only [PolyFn.ev_pull, map_mul, ev_formFn, this, ← two_mul, ← mul_neg, form_smul]

theorem num_single {R : Type} [CommRing R] {n} (Δ : (Fin n ⊕ ι → 𝔾 p) → R) (g : Fin n → 𝔾 p) (J) :
    Gal.num Δ (fun i => .single (g i) 1) Q J = Δ (Sum.elim g fun w => if w ∈ J then (Q w).φ else (Q w).τ) :=
  (congrArg (Gal.app Δ) (funext (by rintro (i | i) <;> rfl))).trans (Gal.app_single _)

set_option maxHeartbeats 600000 in
theorem lead_xiGerms (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (h : IsCh S χ) {c} (hc : fr.IsSen χ c)
    (P : Gal.Point W (ofChar χ) S (etale t S) z c Q) (hT : IsLevel K T) (k : S ∪ primes K Q ⊆ T) (tr : ∀ i, TrivOn χ (Q i).w.D)
    (un : ∀ w ∈ etale t T, TrivOn χ w.D → w ∈ primes K Q) {Δ₀} (h₀ : Gal.IsGal W (ofChar χ) (S ∪ primes K Q) (etale t S) z Δ₀) :
    ∃ d, nT t T χ = Fintype.card ι ∧ Expansion.Lead (nT t T χ) (gm t (xiGerms t W K T χ)) d ∧
      Associated d (restrictedForm t K T W Q (Gal.num Δ₀ c Q)) := by
  have := zpFinite hT
  have h' := h.mono hT (Set.subset_union_left.trans k)
  have pQ := isPrimeSet_primes K.toSubgroup Q
  have cS : above p t.conn ⊆ S := conn_subset.trans h.level.pPlaces_subset
  have dj : ∀ w ∈ S, w ∉ primes K Q := fun w a b => by
    obtain ⟨i, g, rfl⟩ := mem_primes.1 b; exact P.new.not_mem i ((h.level.stable.smul_mem_iff g.2).1 a)
  have diff : ∀ {X}, IsStable K X → IsPrimeSet K.toSubgroup (T \ X) := fun s =>
    ⟨fun g hg w hw => ⟨hT.stable g hg w hw.1, mt (s.smul_mem_iff hg).1 hw.2⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩
  have le : S ⊆ T \ primes K Q := fun w a => ⟨k (.inl a), dj w a⟩
  have e1 : T \ primes K Q ∪ primes K Q = T := Set.diff_union_of_subset fun _ a => k (.inr a)
  obtain ⟨e2, e3⟩ : etale t (T \ primes K Q) ∪ primes K Q = etale t T ∧ etale t S ∪ T \ (S ∪ primes K Q) = etale t (T \ primes K Q) := by
    clear * - cS dj k; unfold etale; generalize primes _ Q = X at *; generalize above p t.conn = Y at *; grind
  have zT : z ∈ etale t T := ⟨k (.inl P.mem.1), P.mem.2⟩
  have a : At t T χ := ⟨h', hK, z, zT⟩
  have n : nT t T χ = Fintype.card ι := nPrimes_eq (u := fun i => (Q i).w)
    ⟨fun i => ⟨e2.le (.inr (P.new.isReps.mem i)), tr i⟩, fun w hw => P.new.isReps.surj w (un w hw.1 hw.2), P.new.inj⟩
  have t1 : ∀ i, pt W T χ (of W (toCl _ T (inK _ (Q i).τ))) = 1 := fun i => by simp [h'.pt_of, tr i _ (τ_mem_D (P.new.deep i))]
  have t2 : ∀ i, pt W T χ (of W (toCl _ T (inK _ (Q i).φ))) = 1 := fun i => by simp [h'.pt_of, tr i _ (φ_mem_D (P.new.deep i))]
  have df := fr.defect ht hK (T := T \ primes K Q) ⟨diff pQ.stable, h.level.pPlaces_subset.trans le⟩ ⟨le P.mem.1, P.mem.2⟩
  obtain ⟨Δ, xi, sp⟩ := Gal.exists_plucker (A := Iwasawa W (Cl K.toSubgroup T)) (ρ := ofChar (universalChar W K.toSubgroup T)) (Q := Q) hp df
    (by rw [e1]; exact isRep_universalChar W hT) ⟨P.new.deep, fun i a => a.2 (P.new.isReps.mem i), P.new.inj⟩
  rw [e1, e2] at xi
  obtain ⟨u, u0, hu⟩ : ∃ u ≠ 0, ∀ g, pt W T χ (Δ g) = u * Δ₀ g := by
    have st := (h.level.union pQ).stable
    obtain ⟨m, v, hv⟩ := (diff st).exists_reps
    choose φ hφ using fun i => (v i).exists_isFrob K
    have l := h₀.level st hT.stable P.stable (fun _ a => .inl a.1) k P.mem (P.rep.mono Set.subset_union_left) hv (φ := fun i => ⟨_, (hφ i).mem⟩) hφ
    let _ := (pt W T χ).toRingHom.toAlgebra
    have ef : ∀ g, Algebra.ofId _ (𝕌 p) (ofChar (universalChar W K.toSubgroup T) g () ()) = pt W T χ (of W (toCl _ T g)) := fun g =>
      congrArg (pt W T χ) (by simp [universalChar])
    have s := sp (𝕌 p) (Algebra.ofId _ _) fun i => ⟨(ef _).trans (t1 i), (ef _).trans (t2 i)⟩
    rw [e1, show (ofChar (universalChar W K.toSubgroup T)).map (Algebra.ofId _ (𝕌 p)).toRingHom = (ofChar χ).map (.id _) from
      MonoidHom.ext fun g => Matrix.ext fun _ _ => (ef g).trans ((h'.pt_of g).trans (by simp))] at s
    rw [e3] at l
    have : IsLocalHom (algebraMap W (Iwasawa W (Cl K.toSubgroup T))) := ⟨fun a h => by simpa using h.map (aug W _)⟩
    obtain ⟨u, hu⟩ := (l.map hT.toIsPrimeSet df.stable (P.rep.mono (Set.subset_union_left.trans k)) (.id _)
      (algebraMap W (Iwasawa W (Cl K.toSubgroup T))) fun a => ((pt W T χ).commutes a).symm).unique s
    refine ⟨_, mul_ne_zero u.ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => ?_), fun g => (congrFun hu g).trans (mul_assoc ..).symm⟩
    have m := hv.mem i
    exact m.2 (.inr (un _ ⟨m.1, fun a => m.2 (.inl (cS a))⟩ ((h.trivOn_iff (fun a => m.2 (.inl a)) (φ := ⟨_, (hφ i).mem⟩) (hφ i)).2
      (by simpa using (sub_eq_zero.1 e).symm))))
  obtain ⟨v, nv, sim⟩ := Frame.IsXi.sim hp ht (fr := fr) ⟨z, zT, xi⟩ a hc
  have v0 : v ≠ 0 := by rintro rfl; simp at nv
  refine ⟨_, n, lead_gm (isGerms_xiGerms W hp ht) a fun l => ?_,
    associated_unit_mul_left _ _ ((mul_ne_zero (inv_ne_zero v0) u0).isUnit.map (algebraMap (𝕌 p) _))⟩
  obtain ⟨q, rfl, eq⟩ := sim l l.2
  obtain ⟨b, eb, hb⟩ := lead_along (fr := fr) (fun g => lead_lineForm hT _ t1 t2 (Gal.num Δ (fun i => .single (g i) 1) Q) l) c
  simp only [Gal.app_line, show ∀ g, ofChar (universalChar W K.toSubgroup T) g () () = of W (toCl _ T g) by simp [universalChar]] at eq
  simp only [lineForm, form] at eb
  refine ⟨q⁻¹ * b, by rw [n, mul_left_comm, eb.symm.trans eq, ← mul_assoc, PowerSeries.inv_mul_cancel _ v0, one_mul], ?_⟩
  have nm : ∀ (g : Fin fr.n → 𝔾 p) J, pt W T χ (Gal.num Δ (fun i => .single (g i) 1) Q J) = u * Gal.num Δ₀ (fun i => .single (g i) 1) Q J :=
    fun g J => by rw [num_single, num_single, hu]
  have al : ∀ c x y, form (Gal.num Δ₀ c Q) x y = _ := fun c x y => (Gal.app_line (Q := Q) Δ₀ c x y).symm
  simp only [nm, ← mul_form, Gal.app_mul, al, Gal.app_app] at hb
  rw [map_mul, map_mul, hb, constantCoeff_inv, AlgHom.commutes, PolyFn.ev_pull, ev_formFn, al, ← mul_assoc]; rfl

end ArtinSoluble.C.Mix.DistinctLeadingPrimes
