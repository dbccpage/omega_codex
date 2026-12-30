import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Boundary
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Smooth
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.LowRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.MovedStalk
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.ModuloTorusTorsion
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.SpecialPointModules.AgreementOffBoundary
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 400000
namespace ArtinAllFields.CyclicPatchedModules.SpL
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem not_bdryAll_le [IsLocalRing R] (P : Th.UpTo S) {x : Pt O (S.Tor (n + 1)) R} (h : S.IsChart x) :
    ¬ (bdryAll S O _).map x ≤ Th.sheet x ⊔ Ideal.span {(p : R)} := fun k => by
  obtain ⟨I, a, b⟩ := (bdryAll_le_iff ((P.isPrime h).2.2.comap x)).1 (Ideal.map_le_iff_le_comap.1 k)
  have : WellFoundedLT (PrimeSpectrum (S.𝔸 O (n + 1))) := StrictMono.wellFoundedLT (f := fun 𝔱 : PrimeSpectrum _ => 𝔱.1.height) fun a b l => by
    first | exact Ideal.height_strict_mono_of_isPrime (show a.1 < b.1 from l) | exact Ideal.height_strict_mono_of_is_prime (show a.1 < b.1 from l)
  obtain ⟨𝔱, le, m⟩ := exists_minimal_le_of_wellFoundedLT (fun 𝔱 : PrimeSpectrum (S.𝔸 O (n + 1)) => S.IsSeedPt 𝔱.1) ⟨_, h.near.seed.prime⟩ h.near.seed
  exact P.not_famIdeal_le h m.1 le (BaseChange₃.general_regular P.large ⟨m.1, fun 𝔲 s l => m.2 (y := ⟨𝔲, s.prime⟩) s l⟩) a (Ideal.map_le_iff_le_comap.2 b)

theorem sat_all [IsLocalRing R] (P : Th.UpTo S) {x : Pt O (S.Tor (n + 1)) R} (h : S.IsChart x) :
    CyclicPatchedModules.sat (Th.T x ⊔ (tors O _).map x) ((bdryAll S O _).map x) = Th.sheet x := by
  have := h.noetherian
  have m := (P.atLevel n).mem_sheet x h.near h.flat
  have pr := (P.isPrime h).1
  obtain ⟨b, hb, nb⟩ := SetLike.not_le_iff_exists.1 (not_bdryAll_le P h)
  obtain ⟨w, hw⟩ := LevelRaising.exists_mem S
  rw [ArtinAllFieldsProofs.SheetModuleAgreement.saturation_eq_saturation_swap]
  exact le_antisymm (fun r ⟨k, e⟩ => (pr.mem_or_mem ((m _).2 ⟨0, fun _ _ => Ideal.mul_mem_left _ _ (e _ (Ideal.pow_mem_pow hb k))⟩)).resolve_left
    fun l => nb (Ideal.mem_sup_left (pr.mem_of_pow_mem k l))) fun r hr => AdicCompletionLimits.mem_sat_map.2 (((m r).1 hr).imp fun k e b hb =>
      e b (Ideal.pow_right_mono (bdryAll_le ⟨_, S.prime_mem_primes.2 hw⟩) k hb))

theorem mem_sheet_all [IsCNL R] (P : Th.UpTo S) {x : Pt O (S.Tor (n + 1)) R} (h : S.Near x) (fl : x.Flat) (r : R) :
    r ∈ Th.sheet x ↔ ∃ k : ℕ, ∀ b ∈ bdryAll S O (n + 1) ^ k, x b * r ∈ Th.T x ⊔ (tors O _).map x := by
  have : FFinite p (S.𝔸 O (n + 1)) := Sd.isFFinite_iwasawa
  obtain ⟨A, _, _, _, y, g, st, _, f, eq⟩ := Sd.exists_stalk p x
  obtain rfl : x = Pt.map y g := eq
  have ch : S.IsChart y := ⟨.of_complete (by simpa only [Pt.centre_map] using h.seed), inferInstance, st.flat, st.etale, inferInstance⟩
  rw [← AdicCompletionLimits.mem_sat_map, P.sheet_map ch.near h, (P.atLevel n).T_map y g ch.near h, ← sat_all P ch, ArtinAllFieldsProofs.SheetModuleAgreement.saturation_eq_saturation_swap, AdicCompletionLimits.sat_map (f fl),
    Ideal.map_sup, Ideal.map_map, Ideal.map_map, Pt.map]

open ArtinAllFieldsProofs.SheetModuleAgreement in
theorem sheet_head_all {N : ℕ} {B : Type} [CommRing B] [IsCNL B] {δ : Pt O (S.Tor N) B} (le : n + 1 ≤ N) (st : IsStalk p δ (residue B)) [CharP (ResidueField B) p]
    (hseed : S.IsSeedPt (δ.pull (EisensteinContinuation₃.head S (n + 1) N)).centre) (P : Th.UpTo S) :
    AdicCompletionLimits.sat ((bdryAll S O (n + 1)).map (δ.pull (EisensteinContinuation₃.head S (n + 1) N)))
      (Th.T (δ.pull (EisensteinContinuation₃.head S (n + 1) N)) ⊔ (tors O _).map δ) =
      Th.sheet (δ.pull (EisensteinContinuation₃.head S (n + 1) N)) ⊔ (tors O _).map δ := by
  have h := P.atLevel n
  let hd := EisensteinContinuation₃.head S (n + 1) N
  let x := δ.pull hd
  have := IsCoef.pComplete (p := p) (O := O)
  have p0 : (p : B) ∈ maximalIdeal B := (residue_eq_zero_iff _).1 (by simp)
  have hE : (S.eis O (n + 1)).map x ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 hseed.eis_le
  have near : S.Near x := ⟨complete_of_le inferInstance (IsNoetherian.noetherian _) (hE.trans Ideal.le_radical), hseed⟩
  have fl : x.Flat := ArtinAllFieldsProofs.SheetModuleAgreement.flat_head le st.flat
  obtain ⟨πH, hπ, hπ'⟩ := ArtinAllFieldsProofs.SheetModuleAgreement.exists_split (S := S)
  let π : S.Tor N →ₜ* S.Tor N :=
    ⟨.mk' (fun t i => if i.1 < n + 1 then t i else πH (t i)) fun a b => funext fun i => by
        simp only [Pi.mul_apply, map_mul]; split_ifs <;> rfl,
      continuous_pi fun i => by
        by_cases hi : i.1 < n + 1
        · exact (continuous_apply i).congr fun t => (if_pos hi).symm
        · exact ((map_continuous πH).comp (continuous_apply i)).congr fun t => (if_neg hi).symm⟩
  have π_apply : ∀ t i, π t i = if i.1 < n + 1 then t i else πH (t i) := fun _ _ => rfl
  have π_head : π.comp hd = hd := by
    ext t i
    change π (hd t) i = hd t i
    rw [π_apply]
    split_ifs with hi
    · rfl
    · rw [show hd t i = 1 from dif_neg hi, map_one]
  have fin_div : ∀ t, IsOfFinOrder (t / π t) := fun t => IsOfFinOrder.pi fun i => by
    rw [Pi.div_apply, π_apply]
    split_ifs
    · rw [div_self']; exact IsOfFinOrder.one
    · exact hπ _
  let V := (tors O (S.Tor N)).map δ
  have chr_mem : ∀ a : S.Tor N, IsOfFinOrder a → (δ.chr a : B) - 1 ∈ V := fun a ha => by
    simp only [V, tors, Pt.map_augIdeal]
    exact Ideal.subset_span ⟨a, ha, rfl⟩
  have V_le : V ≤ maximalIdeal B := by
    simp only [V, tors, Pt.map_augIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨m, hm⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ha
    refine (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero (n := p ^ m) ?_)
    rw [map_sub, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hm]
    simp
  have chr_eq : ∀ t, (δ.chr (π t) : B) - δ.chr t ∈ V := fun t => by
    have := V.mul_mem_left (-(δ.chr (π t) : B)) (chr_mem _ (fin_div t))
    rw [mul_sub, mul_one, neg_mul, ← Units.val_mul, ← map_mul, mul_div_cancel] at this
    rwa [sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at this
  have : IsAdicComplete (RingHom.ker (residue B)) B := by rw [ker_residue]; infer_instance
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := st.etale.lift (residue B) residue_surjective
    (by simp) (δ.pull π) (residue B) ((Pt.pull_id (x := δ.map (residue B))).symm.trans
      (Pt.pull_congr (x := δ.map (residue B)) (φ := .id _) (ψ := π) fun t => Units.ext (sub_eq_zero.1 (by
        simp only [Pt.coe_chr_map, ContinuousMonoidHom.id_toFun, ← map_sub]
        exact (residue_eq_zero_iff _).2 (by simpa using V.neg_mem (chr_eq t) |> fun h => V_le h)))))
  have r_res : ∀ b, r b - b ∈ maximalIdeal B := fun b => (residue_eq_zero_iff _).1 (by
    rw [map_sub, sub_eq_zero]; exact RingHom.congr_fun r2 b)
  have rx : x.map r = x := by
    change (δ.map r).pull hd = δ.pull hd
    rw [show δ.map r = δ.pull π from r1, Pt.pull_pull, π_head]
  have r_sheet : ∀ s ∈ Th.sheet x, r s ∈ Th.sheet x := fun s hs => by
    have := h.sheet_map x r near (by rwa [rx])
    rw [rx] at this
    exact this ▸ Ideal.mem_map_of_mem r hs
  have T_le : Th.T x ⊔ (tors O _).map x ≤ Th.sheet x := fun s hs =>
    (mem_sheet_all P near fl s).2 ⟨0, fun _ _ => Ideal.mul_mem_left _ _ hs⟩
  have r_V : ∀ v ∈ V, r v ∈ Th.sheet x := by
    suffices V ≤ (Th.sheet x).comap r from fun v hv => this hv
    simp only [V, tors, Pt.map_augIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    let b : S.Tor (n + 1) := fun i => a (Fin.castLE le i)
    have hb : π a = hd b := funext fun i => by
      by_cases hi : i.1 < n + 1
      · rw [π_apply, if_pos hi, show hd b i = b ⟨i.1, hi⟩ from dif_pos hi]; rfl
      · rw [π_apply, if_neg hi, show hd b i = 1 from dif_neg hi, hπ' _ (ha.apply i)]
    have e : r (δ.chr a : B) = (x.chr b : B) := by
      rw [← Pt.coe_chr_map, show δ.map r = δ.pull π from r1, Pt.chr_pull, hb, ← Pt.chr_pull]
    simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one, e]
    refine T_le (Ideal.mem_sup_right ?_)
    simp only [tors, Pt.map_augIdeal]
    exact Ideal.subset_span ⟨b, IsOfFinOrder.pi fun i => ha.apply _, rfl⟩
  have r_mod : ∀ b, r b - b ∈ V := by
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top V_le)
    let q := Ideal.Quotient.mk V
    have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have hq : IsHausdorff ((maximalIdeal B).map q) (B ⧸ V) :=
      .of_le_jacobson _ _ ((((local_hom_TFAE q).out 1 3 :) : IsLocalHom q ↔ (maximalIdeal B).map q ≤ maximalIdeal (B ⧸ V)).1
        (IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective) |>.trans (maximalIdeal_le_jacobson _))
    suffices q.comp r = q from fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun this b)
    refine st.etale.ext ((maximalIdeal B).map q) (Ideal.le_radical (by simpa using Ideal.mem_map_of_mem q p0)) ?_ fun b => ?_
    · rw [RingHom.comp_assoc, r1]
      refine (congrArg (fun z => Pt.map z q) rfl).trans ((Pt.map_pull (x := δ) q π).symm.trans
        ((Pt.pull_congr (x := δ.map q) (φ := π) (ψ := .id _) fun t => Units.ext ?_).trans (Pt.pull_id _)))
      exact Ideal.Quotient.eq.2 (chr_eq t)
    · rw [RingHom.comp_apply, ← map_sub]; exact Ideal.mem_map_of_mem q (r_res b)
  have tors_V : (tors O _).map x ≤ V := by
    simp only [tors, Pt.map_augIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [SetLike.mem_coe, x, Pt.chr_pull]
    exact chr_mem _ (hd.toMonoidHom.isOfFinOrder ha)
  refine le_antisymm (fun y hy' => ?sat) (sup_le (fun s hs => ?sheet) (le_sup_right.trans (AdicCompletionLimits.le_sat _ _)))
  case sat =>
    obtain ⟨k, hy⟩ := hy'
    have ry : r y ∈ Th.sheet x := by
      obtain ⟨K, hK⟩ := sat_uniform ((bdryAll S O (n + 1)).map x) (Th.T x ⊔ (tors O _).map x)
      refine (mem_sheet_all P near fl _).2 ⟨K + k, fun b hb => ?_⟩
      suffices (bdryAll S O (n + 1)).map x ^ (K + k) ≤ Submodule.comap (LinearMap.mulRight B (r y)) (Th.T x ⊔ (tors O _).map x) from
        this (Ideal.map_pow x _ _ ▸ Ideal.mem_map_of_mem _ hb)
      rw [pow_add, Ideal.mul_le]
      intro c hc d hd'
      refine show c * d * r y ∈ _ from mul_assoc c d (r y) ▸ hK (Ideal.mul_mem_mul hc ?_)
      have m : ∀ d ∈ (bdryAll S O (n + 1)).map x ^ k, d * r y ∈ Th.sheet x := by
        rw [← Ideal.map_pow]
        intro d hd
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [add_mul]; exact add_mem ha hb)
          (fun c a _ ha => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha) hd
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨s, hs, v, hv, e⟩ := Submodule.mem_sup.1 (sup_le_sup_right (le_sup_left.trans T_le) V
          (hy (x a) (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha)))
        have := congrArg r e
        rw [map_add, map_mul, show r (x a) = x a from RingHom.congr_fun rx a] at this
        exact this ▸ add_mem (r_sheet s hs) (r_V v hv)
      obtain ⟨k', hk'⟩ := (mem_sheet_all P near fl _).1 (m d hd')
      exact AdicCompletionLimits.mem_sat_map.2 ⟨k', hk'⟩
    exact sub_sub_cancel (r y) y ▸ sub_mem (Ideal.mem_sup_left ry) (Ideal.mem_sup_right (r_mod y))
  case sheet =>
    obtain ⟨k, hk⟩ := (mem_sheet_all P near fl _).1 hs
    exact AdicCompletionLimits.mem_sat_map.2 ⟨k, fun b hb => sup_le_sup_left tors_V _ (hk b hb)⟩

variable (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (e : ℕ → Bool)
include H

theorem T_low : a.T e (j + 1) = (Pa.toEnds.hat e (σ.δ.pull (head S (j + 1) _))).map a.f := by
  have := σ.stalk.cnl
  let δh : S.Tor (j + 1) →ₜ* S.Tor (n + 2) := (ContinuousMonoidHom.id _).comp (head S (j + 1) _)
  have ul := ArtinAllFields.CyclicPatchedModules.S1.isUltra_comap a.ultra (push O (head S (j + 1) (n + 2))).toRingHom
  have hb : (base a.y).pull δh = σ.δ.pull (head S (j + 1) _) := by rw [a.base_eq]; rfl
  have gd : Pa.IsGoodPt a.z e δh a.pt := (a.good e).head H.imports le_rfl (by omega)
  show Pa.movedModuleIdeal a.z e δh a.pt = _
  rw [ArtinAllFields.CyclicPatchedModules.S1.movedModuleIdeal_eq_lowestRankIdeal H.imports gd, At.pt,
    (MovedPoints.IsUltraMove.mk H.imports σ.large ⟨_, a.word, ul⟩ : MovedPoints.IsUltraMove Pa a.z δh a.y).lowestRankIdeal_comp_ringHom a.f,
    ArtinAllFields.CyclicPatchedModules.S1.lowestRankIdeal_eq_hat H.imports σ.large e a.word (δ := δh) ul (by rw [hb]), hb]

theorem X_low : a.X (j + 1) = (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map a.f := by
  have s := σ.katz.seed
  have P := H.partI.upTo σ.large
  have hp : (p : σ.B) ∈ maximalIdeal σ.B := map_natCast σ.δ p ▸ σ.eis_le p_mem_eis
  have := Sheet.IsCoord.charP_residue hp
  have t : Pa.toEnds.hat (fun _ => true) (σ.δ.pull (head S (j + 1) _)) = Th.T (σ.δ.pull (head S (j + 1) _)) := AdicCompletionLimits.hat_eq_of_artinian _ s fun C _ _ _ q hq =>
    (H.gives.T_eq σ.large _ hq).symm.trans ((P.atLevel _).T_map _ q (.of_complete s) (AdicCompletionLimits.near_of_nil hq))
  rw [At.X, At.T₀, ArtinAllFieldsProofs.SheetModuleAgreement.saturation_eq_saturation_swap, At.bdry, T_low H, t, Pt.map_pull]
  simp only [Pt.map, ← Ideal.map_map]
  rw [← Ideal.map_sup, ← AdicCompletionLimits.sat_map a.stalk.flat]
  exact congrArg (Ideal.map a.f) (sheet_head_all (by omega) σ.stalk s P)

theorem agree (e' : ℕ → Bool) {i : ℕ} (lo : j.1 + 1 ≤ i) (hi : i ≤ n + 2) : ∃ m : ℕ, a.bdry i ^ m * a.T e i ≤ a.T e' i := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h₁ := (a.good e).head H.imports lo hi
  have h₂ := (a.good e').head H.imports lo hi
  obtain ⟨w, hw, hw', -⟩ := h₁.exists_word H.imports h₂ a.sec
  obtain ⟨v, D⟩ := h₁.defines H.imports hw
  obtain ⟨v', D'⟩ := h₂.defines H.imports hw'
  suffices a.bdry (i + 1) ≤ ((a.T e' (i + 1)).colon (a.T e (i + 1) : Set a.R)).radical by
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
    exact ⟨m, Ideal.mul_le.2 fun r hr s hs => Submodule.mem_colon.1 (hm hr) s hs⟩
  refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
  obtain ⟨k, hk⟩ := ArtinAllFieldsProofs.SheetModuleAgreement.agree_off H.imports σ.large.toFull hw.letter D D' fun _ h _ => bdryAll_le_famIdeal h hb
  refine ⟨k, Submodule.mem_colon.2 fun s hs => ?_⟩
  have := hk s hs
  change a.f (base a.y (push O ((ContinuousMonoidHom.id _).comp (head S (i + 1) (n + 2))) b)) ^ k * s ∈ _ at this
  rw [a.base_eq] at this
  exact this

end ArtinAllFields.CyclicPatchedModules.SpL
