import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open ArtinAllFields ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O]

theorem saturation_eq_saturation_swap {R : Type} [CommRing R] (I 𝔟 : Ideal R) : CyclicPatchedModules.sat I 𝔟 = AdicCompletionLimits.sat 𝔟 I := by
  have mono : Monotone fun m : ℕ => I.colon (𝔟 ^ m : Ideal R) := fun a b h =>
    Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)
  ext r
  rw [CyclicPatchedModules.sat, Submodule.mem_iSup_of_directed _ mono.directed_le]
  refine exists_congr fun k => ?_
  rw [Submodule.mem_colon]
  exact forall₂_congr fun b _ => by rw [smul_eq_mul, mul_comm]

theorem sat_uniform {R : Type} [CommRing R] [IsNoetherianRing R] (𝔟 J : Ideal R) :
    ∃ K : ℕ, 𝔟 ^ K * AdicCompletionLimits.sat 𝔟 J ≤ J := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (AdicCompletionLimits.sat 𝔟 J)
  have key : ∀ r ∈ s, ∃ k : ℕ, ∀ b ∈ 𝔟 ^ k, b * r ∈ J := fun r hr => hs.le (Submodule.subset_span hr)
  choose k hk using key
  refine ⟨s.attach.sup fun r => k r.1 r.2, Ideal.mul_le.2 fun b hb r hr => ?_⟩
  have : AdicCompletionLimits.sat 𝔟 J ≤ Submodule.comap (LinearMap.mulLeft R b) J := hs.ge.trans (Submodule.span_le.2 fun r hr => ?_)
  · exact this hr
  · exact hk r hr b (Ideal.pow_le_pow_right (Finset.le_sup (f := fun r : {x // x ∈ s} => k r.1 r.2) (Finset.mem_attach _ ⟨r, hr⟩)) hb)

variable {N : ℕ} {B : Type} [CommRing B] [IsCNL B] {δ : Pt O (S.Tor N) B}

theorem head_apply {k : ℕ} (t : S.Tor k) (i : Fin N) : EisensteinContinuation₃.head S k N t i = if h : i.1 < k then t ⟨i.1, h⟩ else 1 := rfl

theorem head_self : EisensteinContinuation₃.head S N N = .id (S.Tor N) := by
  ext t i
  exact (head_apply t i).trans (dif_pos i.2)

theorem flat_head {k : ℕ} (le : k ≤ N) (h : δ.Flat) : (δ.pull (EisensteinContinuation₃.head S k N)).Flat := by
  induction N, le using Nat.le_induction with
  | base => rwa [head_self, Pt.pull_id]
  | succ N le ih =>
    have : (EisensteinContinuation₃.head S k (N + 1)) = (S.trunc N).comp (EisensteinContinuation₃.head S k N) := by
      ext t i
      induction i using Fin.lastCases with
      | last => simp [ContinuousMonoidHom.comp_toFun, head_apply, Common.trunc_eq, Nat.not_lt.2 le]
      | cast i => simp [ContinuousMonoidHom.comp_toFun, head_apply, Common.trunc_eq]
    rw [this, ← Pt.pull_pull]
    exact ih (Common.flat_trunc h)

theorem exists_split : ∃ π : S.H →ₜ* S.H, (∀ a, IsOfFinOrder (a / π a)) ∧ ∀ a, IsOfFinOrder a → π a = 1 := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.H
  refine ⟨(⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩ : _ →ₜ* S.H).comp ((ContinuousMonoidHom.inr (CommGroup.torsion S.H) _).comp
    ((ContinuousMonoidHom.snd _ _).comp (⟨e.toMulEquiv.toMonoidHom, e.continuous⟩ : S.H →ₜ* _))), fun a => ?_, fun a ha => ?_⟩
  · change IsOfFinOrder (a / e.symm (1, (e a).2))
    have : a / e.symm (1, (e a).2) = ((e a).1 : S.H) := by
      rw [div_eq_iff_eq_mul, ← he, ← map_mul]
      simp
    rw [this]
    exact (e a).1.2
  · change e.symm (1, (e a).2) = 1
    have h2 : e a = ((⟨a, ha⟩ : CommGroup.torsion S.H), 1) := e.symm.injective (by simp [he])
    rw [h2]
    exact map_one _

theorem sheet_head {n : ℕ} (le : n + 1 ≤ N) (st : IsStalk p δ (residue B)) [CharP (ResidueField B) p]
    (hseed : S.IsSeedPt (δ.pull (EisensteinContinuation₃.head S (n + 1) N)).centre) {Th : Theory E O} (h : Th.AtLevel S (n + 1)) :
    AdicCompletionLimits.sat ((S.bdry O (n + 1)).map (δ.pull (EisensteinContinuation₃.head S (n + 1) N)))
      (Th.T (δ.pull (EisensteinContinuation₃.head S (n + 1) N)) ⊔ (tors O _).map δ) =
      Th.sheet (δ.pull (EisensteinContinuation₃.head S (n + 1) N)) ⊔ (tors O _).map δ := by
  let hd := EisensteinContinuation₃.head S (n + 1) N
  let x := δ.pull hd
  have := IsCoef.pComplete (p := p) (O := O)
  have p0 : (p : B) ∈ maximalIdeal B := (residue_eq_zero_iff _).1 (by simp)
  have hE : (S.eis O (n + 1)).map x ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 hseed.eis_le
  have near : S.Near x := ⟨complete_of_le inferInstance (IsNoetherian.noetherian _) (hE.trans Ideal.le_radical), hseed⟩
  have fl : x.Flat := flat_head le st.flat
  obtain ⟨πH, hπ, hπ'⟩ := exists_split (S := S)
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
    (h.mem_sheet x near fl s).2 ⟨0, fun _ _ => Ideal.mul_mem_left _ _ hs⟩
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
      obtain ⟨K, hK⟩ := sat_uniform ((S.bdry O (n + 1)).map x) (Th.T x ⊔ (tors O _).map x)
      refine (h.mem_sheet x near fl _).2 ⟨K + k, fun b hb => ?_⟩
      suffices (S.bdry O (n + 1)).map x ^ (K + k) ≤ Submodule.comap (LinearMap.mulRight B (r y)) (Th.T x ⊔ (tors O _).map x) from
        this (Ideal.map_pow x _ _ ▸ Ideal.mem_map_of_mem _ hb)
      rw [pow_add, Ideal.mul_le]
      intro c hc d hd'
      refine show c * d * r y ∈ _ from mul_assoc c d (r y) ▸ hK (Ideal.mul_mem_mul hc ?_)
      have m : ∀ d ∈ (S.bdry O (n + 1)).map x ^ k, d * r y ∈ Th.sheet x := by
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
      obtain ⟨k', hk'⟩ := (h.mem_sheet x near fl _).1 (m d hd')
      exact AdicCompletionLimits.mem_sat_map.2 ⟨k', hk'⟩
    exact sub_sub_cancel (r y) y ▸ sub_mem (Ideal.mem_sup_left ry) (Ideal.mem_sup_right (r_mod y))
  case sheet =>
    obtain ⟨k, hk⟩ := (h.mem_sheet x near fl _).1 hs
    exact AdicCompletionLimits.mem_sat_map.2 ⟨k, fun b hb => sup_le_sup_left tors_V _ (hk b hb)⟩

end ArtinAllFieldsProofs.SheetModuleAgreement
