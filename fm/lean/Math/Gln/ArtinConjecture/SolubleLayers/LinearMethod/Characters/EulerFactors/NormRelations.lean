import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EulerFactors.Forms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IntegralForms
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterEulerFactors
open C C.Mix Filter
open Iwasawa (of IsPrimitive)
open System (zpFinite)
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {F G : P.Form W T} {x y r : Iwasawa W (Cl K.toSubgroup T)} {χ : Z.Twist K}
open System (lower)

theorem app_smul {ι H R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (F : (ι → H) → R) (e : ι → R) (c : ι → _) :
    Gal.app F (fun i => e i • c i) = (∏ i, e i) * Gal.app F c := by
  obtain ⟨f, h, -⟩ := Gal.exists_multilinear F
  rw [h]; exact f.map_smul_univ e c

theorem dagger_scale {ι H R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {χ : H → R} {d d'} {h : ι → H → R} {c : ι → _} (H : Gal.IsDagger χ d h c)
    (e : ι → R) (k : ∀ g, d g = (∏ i, e i) * d' g) : Gal.IsDagger χ d' h fun i => e i • c i := by
  refine ⟨fun i => (map_smul _ _ _).trans (smul_eq_zero_of_right _ (H.1 i)), fun g => ?_⟩
  rw [← H.2, funext k, Gal.app_mul, show ∏ i, e i = ∏ i : Option (ι ⊕ ι), Option.elim' 1 (Sum.elim 1 e) i by simp [Option.elim'], ← app_smul]
  congr 1; funext i; rcases i with _ | _ | _ <;> simp [Option.elim']

theorem values_rescale (hT : IsLevel K T) {d'} (hd : P.IsDets d) (hd' : P.IsDets d') (h : P.Values z t u ω d' F x) :
    ∃ c, IsUnit c ∧ P.Values z t u ω d (fun g => c * F g) x := by
  choose a un e using hd'.unique hT hd
  have this (v) : ∃ b : Fin (P.a v) → _, ∏ i, b i = a v := ⟨Pi.mulSingle ⟨0, GaloisDataExistence₂.a_pos P v⟩ (a v), by simp⟩
  choose b eb using this
  refine ⟨∏ i : P.EmbeddingIndex, b i.1 i.2, by simpa only [Fintype.prod_sigma, eb, IsUnit.prod_univ_iff], fun χ ψ k S X c pt eq cr al hc n => ?_⟩
  have := h χ ψ k S X (fun v i => Mix.ev T W χ (b v i) • c v i) pt eq cr al
    (fun v => (hc v).imp fun _ => .imp_right fun H => dagger_scale H _ fun g => by simp only [Function.comp_apply, e, ← eb, map_mul, map_prod]) n
  rw [app_mul, map_prod, ← app_smul]
  simp only [Places.glue, ← Finsupp.mapDomain_smul]; exact this

theorem isForm_lower (hS : IsLevel K S) (hT : IsLevel K T) (le : S ⊆ T) (h : P.IsForm F) : P.IsForm fun g => lower K.toSubgroup W le (F g) := by
  have := zpFinite hS
  have := zpFinite hT
  have : IsLocalHom (lower K.toSubgroup W le).toRingHom := local_push _
  refine ⟨fun x i => ?_, fun x i j a b => by rw [h.alt x i j a b, map_neg]⟩
  have c := mem_cocycleFam_ofChar_iff_isCont.1 (h.memCocyclesUpdate x i)
  exact mem_cocycleFam_ofChar_iff_isCont.2 ⟨fun a b => by rw [c.1]; simp, c.2.localHom (lower K.toSubgroup W le).toRingHom⟩

variable (t) in
theorem val_level (hK : Ground B K) (hS : IsLevel K S) (hT : IsLevel K T) (le : S ⊆ T) : ∃ (n : ℕ) (w : Fin n → Place p) (φ : Fin n → K.toSubgroup),
    IsReps K (T \ S) w ∧ (∀ i, (w i).IsFrob K (φ i)) ∧ ∀ {ψ k S' X}, (halfSystemType B t).Crit k → IsAlgSeq B.toZ S ψ k S' X →
      ∃ e, Ultra.HasLim e (∏ i, (1 - Mix.up ψ (φ i) : 𝕌 p)) ∧
        ∀ᶠ m in NatHyperfilter, (halfSystemType B t).val (fixedGrp K) (MixedFunctionalEquation.sq T m) ∅ (X m) = e m * (halfSystemType B t).val (fixedGrp K) (S' m) ∅ (X m) := by
  have D := hT.1.diff hS.stable
  obtain ⟨n, w, hw⟩ := D.exists_reps
  choose v hv using fun i => Z.exists_ofSeq_mem_prime K (w i)
  have pe i := Place.prime_eq_of_mem (hv i)
  have sub (i) : (w i).prime K ⊆ T \ S := fun _ ⟨g, m, e⟩ => e ▸ D.stable g m _ (hw.mem i)
  have R : IsReps K (T \ S) fun i => Place.ofSeq p (v i) := ⟨fun i => sub i (hv i), fun x m => (hw.surj x m).imp fun i h => (pe i).ge h,
    fun i j g m e => let ⟨g, m, e⟩ := (((pe j).symm.trans (Place.prime_eq_of_mem ⟨g, m, e⟩)).trans (pe i)).le (Place.mem_prime_self _ _); hw.inj i j g m e⟩
  choose φ fr hφ using fun i => (MixedFunctionalEquation.fieldSeq hK.fixed).exists_frob (v i)
  refine ⟨n, _, fun i => ⟨_, (hφ i).mem⟩, R, hφ, fun {ψ k S' X} cr al =>
    ⟨fun m => ∏ i, (1 - X m (φ i m)), .prod _ fun i _ => Ultra.HasLim.one.sub (al.lim (φ i) (hφ i).mem), ?_⟩⟩
  rw [← Set.union_diff_cancel le, show T \ S = ⋃ i ∈ Finset.univ, (Place.ofSeq p (v i)).prime K from
    subset_antisymm (fun x m => (R.surj x m).elim fun i h => Set.mem_iUnion₂.2 ⟨i, by simp, h⟩) (Set.iUnion₂_subset fun i _ => (pe i).le.trans (sub i))]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => exact (MixedFunctionalEquation.sq_eq al.level).mono fun m e => by simp [e]
  | insert i s ni ih =>
    have hU := hS.union (System.isPrimeSet_biUnion (fun i => Place.ofSeq p (v i)) s)
    rw [Finset.set_biUnion_insert, ← Set.union_assoc, Set.union_right_comm]
    filter_upwards [ih, MixedFunctionalEquation.sq_add hK.fixed hU.1 (v i), fr i, (AlgebraicSequences₂.mono al (MixedFunctionalEquation.sq_spec hU.1) Set.subset_union_left).alg, MixedFunctionalEquation.sq_lev hK.fixed hU,
      ((MixedFunctionalEquation.sq_spec hU.1).not_mem (v i)).1 fun h => h.elim (R.mem i).2 fun h =>
        let ⟨j, k, g, m, e⟩ := Set.mem_iUnion₂.1 h; ni (R.inj j i g m e ▸ k)] with m ih e f a l n
    rw [e, (good B t).val_norm a.2 cr l a.1 (Set.empty_subset _) n f, ih, Finset.prod_insert ni, mul_assoc]

variable (P W z t u) in
theorem exists_euler (hK : Ground B K) (hω : IsBranch ω) (un : Z.UnrOut S ω) (hS : IsLevel K S) (hT : IsLevel K T) (le : S ⊆ T) :
    ∃ e : Iwasawa W (Cl K.toSubgroup S),
      (∀ 𝔓 : Ideal _, 𝔓.IsPrime → e ∈ 𝔓 → ∃ w ∈ T \ S, ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ 1 - of W (toCl _ S φ ^ 2) ∈ 𝔓) ∧
      (∀ x, P.HasForm W T z t u ω x → P.HasForm W S z t u ω (e * lower K.toSubgroup W le x)) ∧
      (P.Holds W T z t u ω → ∀ d Δ, P.IsDets d → P.IsStrictGaloisForm ω Δ → ∃ c, IsUnit c ∧ P.Values z t u ω d (fun g => e * (c * Δ g)) (e * 1)) := by
  have := zpFinite hS
  have := zpFinite hT
  obtain ⟨n, w, φ, R, hφ, H⟩ := val_level t hK hS hT le
  let j := (lower K.toSubgroup W le).toRingHom
  have : IsLocalHom j := local_push _
  have uv (T g a b) : univ W T ω g a b = algebraMap W _ (algebraMap ℤ_[p] W (ω g)) * of W (toCl _ T g) := by simp [univ]
  let e := ∏ i, (1 - univ W S ω (φ i) () ())
  obtain ⟨d', hd'⟩ := P.exists_isDets W hK hT
  have val {d F x} (hd : P.IsDets d) (h : P.Values z t u ω d' F x) : ∃ c, IsUnit c ∧ P.Values z t u ω d (fun g => c * j (F g)) (e * j x) := by
    refine values_rescale hS hd (d' := fun v => j ∘ d' v) (fun v => hd'.baseChange hT j v fun g => by simp [j]) fun χ ψ k S' X c pt eq cr al hc ne => ?_
    obtain ⟨a, la, ea⟩ := H cr al
    rw [show ∏ i, (1 - Mix.up ψ (φ i) : 𝕌 p) = Mix.ev S W χ e by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_sub, map_one, uv, map_mul, AlgHom.commutes, Mix.Coef.zp, pt.ev_of hS]
      exact congrArg (1 - ·) ((congrArg Mix.emb ((eq _).trans (Algebra.smul_def ..))).trans (map_mul ..))] at la
    have lo : ∀ x, Mix.ev S W χ (j x) = _ := Wt0.ev_lower pt hS hT le
    simp only [Function.comp_def, map_mul, lo, mul_ne_zero_iff] at ne hc ⊢
    rw [mul_comm (Mix.ev S W χ e), ← div_div, div_eq_mul_inv]
    refine ((h χ ψ k _ X c (Wt0.pt_mono pt le) eq cr (AlgebraicSequences₂.mono al (MixedFunctionalEquation.sq_spec hT.1) le) hc ne.2).mul (la.inv ne.1)).congr ?_
    filter_upwards [ea, la.tendsto_norm.eventually_ne (norm_ne_zero_iff.2 ne.1)] with m e n
    rw [e, mul_assoc, mul_comm (a m), mul_inv_cancel_right₀ (norm_ne_zero_iff.1 n)]
  refine ⟨e, fun 𝔓 _ m => ?_, fun x h d hd => ?_, fun h d Δ hd ⟨y, hy, hΔ⟩ => ?_⟩
  · obtain ⟨i, -, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m
    have := 𝔓.mem_of_dvd (one_sub_dvd_one_sub_pow _ 2) m
    exact ⟨_, R.mem i, _, hφ i, by simpa only [uv, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ↓hω.sq, Units.val_one, map_one, one_mul] using this⟩
  · obtain ⟨F, hF, v⟩ := h d' hd'
    obtain ⟨c, -, v⟩ := val hd v
    exact ⟨_, (isForm_lower hS hT le hF).mul c, v⟩
  have rT := GaloisDataExistence₂.isRep_univ W hT hω (un.mono le)
  have hy' : y ∈ T \ pPlaces p := ⟨le hy.1, hy.2⟩
  have st {T} (h : IsLevel K.toSubgroup T) := (h.1.diff (isLevel_pPlaces K.toSubgroup).stable).stable
  obtain ⟨Δ', h'⟩ := Gal.exists_isGal (GaloisDataExistence₂.defect P hK hT hy') rT
  obtain ⟨c', hc', v⟩ := h d' Δ' hd' ⟨y, hy', h'⟩
  obtain ⟨c, hc, v⟩ := val hd v
  have a := hΔ.level hS.stable hT.stable (st hS) Set.diff_subset le hy (GaloisDataExistence₂.isRep_univ W hS hω un) R hφ
  have b := h'.map hT.1 (st hT) rT j j fun _ => rfl
  rw [show (univ W T ω).map j = univ W S ω from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [j, uv]] at b
  rw [Set.union_comm, Set.diff_union_diff_cancel le hS.2] at a
  obtain ⟨r, q⟩ := a.unique b
  refine ⟨c * j c' * r, (hc.mul (hc'.map j)).mul r.isUnit, (congrArg₂ _ (funext fun g => ?_) (by rw [map_one])).mp v⟩
  rw [map_mul, show j (Δ' g) = r * (e * Δ g) from congrFun q g]; ring

theorem far_ne (hT : IsLevel K T) {g k} (h : IsFar B g) (hχ : Crit B T t χ k) : 1 - of W (toCl _ T g ^ 2) ∉ RingHom.ker (Mix.ev T W χ) := by
  rw [RingHom.mem_ker, map_sub, map_one, ← map_pow, hχ.toIsPt.ev_of hT, sub_eq_zero]
  exact fun e => h.inf _ _ _ _ hχ (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, map_pow χ g 2 ▸ Units.ext (Mix.emb.injective ((map_one _).trans e).symm)⟩)

variable (W) in
theorem exists_prime (hT : IsLevel K T) : ∃ 𝔓 : Ideal (Iwasawa W (Cl K.toSubgroup T)), 𝔓.IsPrime ∧ (∀ x ∉ 𝔓, x ∈ nonZeroDivisors _) ∧
    ∀ (l : Dir p _) g, l g ≠ 1 → 1 - of W g ∉ 𝔓 :=
  have := zpFinite hT
  ⟨(nilradical _).comap (Iwasawa.mapCoeff _ (IsLocalRing.residue W)), ⟨(Ideal.ne_top_iff_one _).2 (Iwasawa.IsPrimitive.of_isUnit isUnit_one),
    fun h => or_iff_not_and_not.2 fun k => Iwasawa.isPrimitive_mul.2 k h⟩, fun _ => Iwasawa.IsPrimitive.mem_nonZeroDivisors, fun _ _ => isPrimitive_euler W⟩

end ArtinSoluble.L.CharacterCase.CharacterEulerFactors
