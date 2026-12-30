import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Mellin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : Z.Twist K} {c : fr.Vec (𝕌 p)} {F : fr.Form T W} {u₀ : 𝕌 p}

theorem pt_mono (h : IsPt S χ) (k : S ⊆ T) : IsPt T χ := ⟨h.unr.mono k, h.pro⟩

theorem ev_comp (h : IsPt S χ) (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T) : (ev S W χ).comp (lower K.toSubgroup W k) = ev T W χ :=
  (pt_mono h k).eq_ev hT _ fun g => by simp [h.ev_of hS]

theorem ev_lower (h : IsPt S χ) (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T) (x) : ev S W χ (lower K.toSubgroup W k x) = ev T W χ x := by
  rw [← ev_comp h hS hT k, AlgHom.comp_apply]

theorem val_taylor (h : IsPt S χ) (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T) (l n) :
    Mix.val (taylor k l n F) χ c = coeff n (along F (ev T W χ) c l) := by
  rw [along, coeff_mk, ← ev_comp h hS hT k]; rfl

theorem app_smul {R : Type} [CommRing R] (f : Iwasawa W (Cl K.toSubgroup T) →+* R) (x : Iwasawa W (Cl K.toSubgroup T)) (c) :
    Gal.app (f ∘ (x • F)) c = f x * Gal.app (f ∘ F) c := by
  rw [← Gal.app_mul]; congr 1; ext g; exact map_mul f x (F g)

theorem val_smul (x : Iwasawa W (Cl K.toSubgroup T)) : Mix.val (x • F) χ c = ev T W χ x * Mix.val F χ c := app_smul (ev T W χ).toRingHom x c

theorem isForm_smul (h : fr.IsForm F) (x : Iwasawa W (Cl K.toSubgroup T)) : fr.IsForm (x • F) :=
  ⟨fun y hy i => Submodule.smul_mem _ x (h.cocycleInEachVariable y hy i), fun y hy i j a b => by simp [h.alt y hy i j a b]⟩

theorem coeff_mem_pow {A R : Type} [CommRing A] [CommRing R] (f : A →+* R⟦X⟧) {I : Ideal A} {J : Ideal R} (h : ∀ x ∈ I, constantCoeff (f x) ∈ J)
    {m : ℕ} {x} (hx : x ∈ I ^ m) (n) : coeff n (f x) ∈ J ^ (m - n) := by
  induction m generalizing x n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun _ _ a b => by rw [map_add, map_add]; exact add_mem a b
    rw [map_mul, coeff_mul]
    refine sum_mem ?_
    rintro ⟨i, _ | j⟩ e <;> simp at e
    · exact Ideal.pow_le_pow_right (n := m - i + 1) (by omega) (pow_succ J _ ▸ Ideal.mul_mem_mul (ih ha i) (by simpa using h b hb))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih ha i))

theorem isForm_taylor (ht : t.Good) (hK : t.Over K) (h : fr.IsForm F) (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T) {l} (hl : l ∈ V t K T) (n) :
    fr.IsForm (taylor k l n F) := by
  have := zpFinite hS
  have := zpFinite hT
  have lin : ∀ T (w : Place p) (a v), ((MatRep.ofChar (universalChar W K.toSubgroup T)).loc w).lin a v () = of W (toCl _ T ⟨a.1, a.2.2⟩) * v () :=
    fun T w a v => (Fintype.sum_unique fun j => MatRep.ofChar (universalChar W K.toSubgroup T) ⟨a.1, a.2.2⟩ () j * v j).trans (congrArg (· * v ()) (MatRep.ofChar_apply (universalChar W K.toSubgroup T) ⟨a.1, a.2.2⟩ () ()))
  refine ⟨fun x hx i => ⟨fun a b => funext fun () => ?_, .pi fun _ => isCont_self_iff.mpr fun m g => ?_, nofun⟩,
    fun x hx i j a b => by simp [taylor, h.alt x hx i j a b]⟩
  · have e := congrFun ((h.cocycleInEachVariable x hx i).mul a b) ()
    rw [Pi.add_apply, lin] at e ⊢
    rw [taylor, e]
    simp [taylor, hl _ (Frame.place_mem ht hK i) ⟨a.1, a.2.2⟩ a.2.1]
  · filter_upwards [isCont_self_iff.mp ((h.cocycleInEachVariable x hx i).cont.apply ()) (m + n) g] with g' hg
    simpa [taylor] using coeff_mem_pow (ser (lower K.toSubgroup W k) l) (I := IsLocalRing.maximalIdeal _) (J := IsLocalRing.maximalIdeal _)
      (fun x hx u => hx ((isLocalHom_push (p := p) _).1 x (by rwa [constantCoeff_ser] at u))) hg n

theorem mellin_add {F G : (𝕌 p)⟦X⟧} {f g : (Multiplicative ℤ_[p] →* (𝕌 p)ˣ) → 𝕌 p} : Amice.IsMellinTransform F f → Amice.IsMellinTransform G g → Amice.IsMellinTransform (F + G) (f + g) :=
  fun ⟨M, P, a, b, c⟩ ⟨M', P', a', b', c'⟩ => ⟨M + M', P + P', fun N i => by simpa using norm_add_le_of_le (a N i) (a' N i),
    fun N ν h => by simp [b N ν h, b' N ν h], fun n => by simpa using (c n).add (c' n)⟩

open Amice Filter in
theorem mellin_ser_ev (h : IsPt T χ) (hT : IsLevel K T) (fin : IsOfFinOrder χ) (l : Dir p (Cl K.toSubgroup T)) (x) :
    IsMellinTransform (ser (ev T W χ) l x) fun ν => pt W T (up χ * chr l ν) x := by
  have := zpFinite hT
  obtain ⟨ξ, hξ⟩ := PointsOnArcs.descend h
  have op := (PointsOnArcs.of_fin (χ := ξ) (PointsOnArcs.fin_iff.mpr (by simpa only [(toCl_surjective _ T).forall, hξ] using PointsOnArcs.fin_iff.mp fin))).1
  have eξ : ∀ g, ev T W χ (of W g) = emb (ξ g).1 := (toCl_surjective _ T).forall.mpr fun g => by rw [h.ev_of hT, hξ]; rfl
  have eν : ∀ {N} {ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ}, (∀ x, ν x ^ p ^ N = 1) → ∀ g,
      pt W T (up χ * chr l ν) (of W g) = ev T W χ (of W g) * (ν (.ofAdd 1) : 𝕌 p) ^ rs N (l g).toAdd := fun hν =>
    (toCl_surjective _ T).forall.mpr fun g => by rw [(Zero.isCh_mul_chr (h.isCh hT fin) l hν).pt_of, h.ev_of hT, ← char_eq hν]; rfl
  have le : ∀ x {y : 𝕌 p} {ε}, ‖y‖ ≤ ε → ‖ev T W χ x * y‖ ≤ ε := fun x _ _ e => (norm_mul_le_of_le (h.norm_le hT x) e).trans_eq (one_mul _)
  have ex : ∀ N, ∃ P : Polynomial (𝕌 p), Bd 1 P ∧
      (∀ ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ, (∀ x, ν x ^ p ^ N = 1) → pt W T (up χ * chr l ν) x = P.eval ↑(ν (.ofAdd 1))) ∧
      ∀ n ε, (∀ i ∈ Iic n, ∀ a, ‖Z.ofZp p (Ring.choose a i) - (rs N a).choose i‖ ≤ ε) → ‖coeff n (ser (ev T W χ) l x) - (Polynomial.taylor 1 P).coeff n‖ ≤ ε := fun N => by
    obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (Cl K.toSubgroup T), ∀ u ∈ U, ξ u = 1 ∧ rs N (l u).toAdd = 0 :=
      ⟨⟨ξ.ker ⊓ ((Aux.red p N).comp l).ker, op.inter ((isOpen_discrete {1}).preimage ((Aux.red p N).comp l).continuous)⟩, fun u h => ⟨h.1, (ZMod.val_eq_zero _).mpr h.2⟩⟩
    revert x
    refine measure_induction U (fun x y a b => ?_) (fun a g => ?_) fun r u hu => ?_
    · obtain ⟨⟨P, a, b, c⟩, Q, a', b', c'⟩ := And.intro a b
      refine ⟨P + Q, a.add a', fun ν h => by simp [b ν h, b' ν h], fun n ε h => ?_⟩
      simp only [map_add, Polynomial.coeff_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c n ε h) (c' n ε h))
    · refine ⟨_, bd_monomial (h.norm_le hT (algebraMap W _ a * of W g)) (rs N (l g).toAdd), fun ν h => by simp [eν h, mul_assoc], fun n ε h => ?_⟩
      rw [taylor_eq_int, int_monomial]
      simpa only [map_mul, ser_algebraMap, ser_of, coeff_C_mul, coeff_bin, Coef.zp, AlgHom.commutes, mul_sub, mul_assoc] using
        le (algebraMap W _ a * of W g) (h n (by simp) (l g).toAdd)
    · refine ⟨0, fun _ => by simp, fun ν h => by simp [eν h, eξ, hU u hu], fun n ε h => ?_⟩
      rw [map_zero, Polynomial.coeff_zero, sub_zero, map_mul, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, n), by simp⟩ fun i hi => le _ ?_
      convert h i.2 (by simp at hi ⊢; omega) (l u).toAdd using 2
      simp only [map_sub, ser_of, eξ, hU u hu, Units.val_one, map_one, one_mul, coeff_bin, Coef.zp]
      cases i.2 <;> simp
  choose P bd val co using ex
  refine ⟨1, P, bd, val, fun n => Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε pos =>
    ((Iic n).eventually_all.mpr fun i _ => ?_).mono fun N h => mem_closedBall_iff_norm'.mpr (co N n ε h)⟩
  have ct : Continuous fun a : ℤ_[p] => Z.ofZp p (Ring.choose a i) := (Z.continuous_ofPadicInt (p := p)).comp (PadicInt.continuous_choose i)
  choose a _ mx using fun N => isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (ct.sub ((isLocallyConstant_rs N).comp fun k => (k.choose i : 𝕌 p)).continuous).norm.continuousOn
  filter_upwards [(tendsto_zero_of_rs_approx (M := 1) ct (a := fun N => Z.ofZp p (Ring.choose (a N) i) - (rs N (a N)).choose i)
    fun N ε h => by simpa [Ring.choose_natCast] using h (a N)) (Metric.closedBall_mem_nhds _ pos)] with N h b
  exact le_trans (mx N (Set.mem_univ b)) (mem_closedBall_zero_iff.mp h)

variable (fr T χ c) in
structure Fin0 : Prop extends IsPt T χ where
  fin : IsOfFinOrder χ
  sen : fr.IsSen (up χ) c

theorem Fin0.mono (h : Fin0 S fr χ c) (k : S ⊆ T) : Fin0 T fr χ c := ⟨pt_mono h.toIsPt k, h.fin, h.sen⟩

theorem along_eq_thetaZeroGerms (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (z : t.IsZero K T (t.zero K T)) {d}
    (e : ∀ χ c, Fin0 T fr χ c → Mix.val F χ c = u₀ * ev T W χ d * t.zero K T fun g => up χ g) (h : Fin0 T fr χ c) {l} (hl : l ∈ V t K T) :
    along F (ev T W χ) c l = PowerSeries.C u₀ * ser (ev T W χ) l d * thetaZeroGerms t K T (up χ) l := by
  have ch := h.isCh hT h.fin
  have m := mellin_ser_ev (W := W) h.toIsPt hT h.fin l
  have a : Amice.IsMellinTransform (along F (ev T W χ) c l) fun ν => Gal.app (pt W T (up χ * chr l ν) ∘ F) c := by
    unfold along Gal.app
    induction Fintype.piFinset fun i => (c i).support using Finset.cons_induction with
    | empty => convert Amice.IsMellinTransform.const (p := p) (0 : 𝕌 p) using 1 <;> ext <;> simp
    | cons g s _ ih => convert mellin_add ((Amice.IsMellinTransform.const (∏ i, c i (g i))).mul (m (F g))) ih using 1 <;> ext <;> simp [-map_prod]
  refine a.ext (Z.continuous_ofPadicInt (p := p)) (((Amice.IsMellinTransform.const u₀).mul (m d)).mul (Zero.mellin_thetaZeroGerms z ch hl)) fun N ν hν => ?_
  replace ch := Zero.isCh_mul_chr ch l hν
  obtain ⟨ψ, hψ, fin, eq⟩ := exists_up ch
  have ker : ∀ i, ∀ g ∈ (fr.place i).D, g ∈ (up ψ).ker.map K.toSubgroup.subtype ↔ g ∈ (up χ).ker.map K.toSubgroup.subtype := fun i g hg =>
    exists_congr fun x => and_congr_left fun e => by simp [eq, chr, hl _ (Frame.place_mem ht hK i) x (by rwa [← e] at hg)]
  simp only [Pi.mul_apply, hψ.eq_ev hT (pt W T (up χ * chr l ν)) fun g => by rw [ch.pt_of, eq]]
  refine (e ψ c ⟨hψ, fin, fun i g hg => have m := h.sen.mem i g hg; ⟨m.1, (ker i g m.1).mpr m.2⟩, fun i f hf => h.sen.wt i f ?_⟩).trans (by rw [eq]; rfl)
  convert hf using 2
  exact Set.ext fun s => (ker i _ (by rw [Frame.place, Place.mem_D_smul]; simpa [decAt, mul_assoc] using B.dec_mem_D 1 s)).symm

end ArtinSoluble.C.Mix.Wt0
