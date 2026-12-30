import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains.CongruenceChainFiniteness
open ArtinAllFields.EF ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Ch ArtinAllFieldsProofs.EfAuto

theorem fg_le {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {L Q : Submodule R M} (hL : L.FG) (h : Q ≤ L) : Q.FG := by
  have := isNoetherian_of_fg_of_noetherian L hL
  have e : (Q.comap L.subtype).map L.subtype = Q := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 h
  rw [← e]; exact (IsNoetherian.noetherian _).map _

theorem fin_cover {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (D : M →ₗ[R] M) (Z : Set M) (L : Submodule R M) (hL : L.FG) (h : ∀ z ∈ Z, ∃ y, z - D y ∈ L) :
    ∃ s : Finset M, (↑s ⊆ Z) ∧ ∀ z ∈ Z, ∃ (c : M → R) (y : M), z = ∑ i ∈ s, c i • i + D y := by
  set Q : Submodule R M := L ⊓ (Submodule.span R Z ⊔ LinearMap.range D) with hQ
  obtain ⟨G, hG⟩ := fg_le hL (inf_le_left : Q ≤ L)
  have key : ∀ G' : Finset M, (↑G' : Set M) ⊆ Q → ∃ F : Finset M, (↑F : Set M) ⊆ Z ∧
      ∀ x ∈ G', x ∈ Submodule.span R (↑F : Set M) ⊔ LinearMap.range D := by
    intro G'
    induction G' using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, by simp, by simp⟩
    | insert g G' _ ih =>
      intro hsub
      obtain ⟨F, hF, hx⟩ := ih fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hg : g ∈ Q := hsub (Finset.mem_insert_self g G')
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_inf.1 hg).2
      obtain ⟨T, hT, haT⟩ := Submodule.mem_span_finite_of_mem_span ha
      have sF : (↑F : Set M) ⊆ ↑(F ∪ T) := by rw [Finset.coe_union]; exact Set.subset_union_left
      have sT : (↑T : Set M) ⊆ ↑(F ∪ T) := by rw [Finset.coe_union]; exact Set.subset_union_right
      refine ⟨F ∪ T, ?_, fun x hx' => ?_⟩
      · rw [Finset.coe_union]; exact Set.union_subset hF hT
      · rcases Finset.mem_insert.1 hx' with rfl | hx'
        · rw [← hab]; exact Submodule.add_mem_sup (Submodule.span_mono sT haT) hb
        · exact SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono (R := R) sF) (LinearMap.range D)) (hx x hx')
  obtain ⟨F, hF, hQF⟩ := key G (by rw [hQ, ← hG]; exact Submodule.subset_span)
  have le : Q ≤ Submodule.span R (↑F : Set M) ⊔ LinearMap.range D := by
    rw [hQ, ← hG]; exact Submodule.span_le.2 fun x hx => hQF x hx
  refine ⟨F, hF, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := h z hz
  have hzQ : z - D y ∈ Q := Submodule.mem_inf.2 ⟨hy, Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.subset_span hz)) (Submodule.mem_sup_right (LinearMap.mem_range_self D y))⟩
  obtain ⟨a, ha, b, ⟨y', rfl⟩, hab⟩ := Submodule.mem_sup.1 (le hzQ)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_finset (R := R)).1 ha
  refine ⟨c, y' + y, ?_⟩
  have hc' : ∑ i ∈ F, c i • i = a := by first | exact hc | exact hc.2
  rw [hc', map_add, ← add_assoc, hab, sub_add_cancel]

section cind
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {N : ℕ} {T : Set (Pl K)}
  {J : Subgroup (GA K N)} {R : Type} [CommRing R]

theorem part_mul_compl (T : Set (Pl K)) (g : GA K N) : part T g * part Tᶜ g = g :=
  ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

variable (p T J) in
def U : Subgroup (GA K N) := cong p K N ⊓ J.comap (part (B := Matrix (Fin N) (Fin N) (Af K)) T)

theorem mem_U {g : GA K N} : g ∈ U p T J ↔ g ∈ cong p K N ∧ part T g ∈ J := Iff.rfl

theorem mem_compactIndMaximalTame {W : Rep.{0} R J} {f : GA K N → W} : f ∈ compactIndMaximalTame p K N T J W ↔
    (∀ b ∈ compactIndRelations p K N T J R, ∀ g, b.2.2 • W.ρ b.2.1 (f (g * b.1)) = f g) ∧
      ∃ C : Set (GA K N), IsCompact C ∧ ∀ g, (∀ b ∈ compactIndRelations p K N T J R, g * b.1 ∉ C) → f g = 0 := Iff.rfl

theorem rel_mem_U (hJ : J ≤ cong p K N) {b : GA K N × J × R} (hb : b ∈ compactIndRelations p K N T J R) : b.1 ∈ U p T J := by
  obtain ⟨h1, h2, -⟩ := hb
  refine mem_U.2 ⟨?_, by rw [h1]; exact b.2.1.2⟩
  rw [← part_mul_compl T b.1]
  exact mul_mem (hJ (by rw [h1]; exact b.2.1.2)) h2

theorem compactInd_left_translate_mem {W : Rep.{0} R J} {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) (g : GA K N) :
    (fun a => f (g * a)) ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h, C, hC, s⟩ := mem_compactIndMaximalTame.1 hf
  refine mem_compactIndMaximalTame.2 ⟨fun b hb x => by simpa only [mul_assoc] using h b hb (g * x), (fun x => g⁻¹ * x) '' C,
    hC.image (continuous_const.mul continuous_id), fun x hx => s (g * x) fun b hb hm => hx b hb ⟨_, hm, ?_⟩⟩
  simp [mul_assoc]

theorem compactInd_indicator_mem (hJ : J ≤ cong p K N) {W : Rep.{0} R J} {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) :
    (U p T J : Set (GA K N)).indicator f ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h, C, hC, s⟩ := mem_compactIndMaximalTame.1 hf
  refine mem_compactIndMaximalTame.2 ⟨fun b hb g => ?_, C, hC, fun g hg => ?_⟩
  · have hb1 := rel_mem_U hJ hb
    by_cases hg : g ∈ U p T J
    · have hgb : g * b.1 ∈ U p T J := mul_mem hg hb1
      rw [Set.indicator_apply, Set.indicator_apply, if_pos (show g * b.1 ∈ (U p T J : Set (GA K N)) from hgb),
        if_pos (show g ∈ (U p T J : Set (GA K N)) from hg)]
      exact h b hb g
    · have hgb : g * b.1 ∉ U p T J := fun m => hg (by simpa using mul_mem m (inv_mem hb1))
      rw [Set.indicator_apply, Set.indicator_apply, if_neg (show g * b.1 ∉ (U p T J : Set (GA K N)) from hgb),
        if_neg (show g ∉ (U p T J : Set (GA K N)) from hg), map_zero, smul_zero]
  · rw [Set.indicator_apply, s g hg]; simp

theorem isCompact_U (hJc : Sh.IsCompactOpenSubgroupAt T J) : IsCompact (U p T J : Set (GA K N)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcl : IsClosed ((J.comap (part (B := Matrix (Fin N) (Fin N) (Af K)) T) : Subgroup (GA K N)) : Set (GA K N)) :=
    Subgroup.isClosed_of_isOpen _ hJc.isOpen
  rw [U, Subgroup.coe_inf]
  exact isCompact_cong.inter_right hcl

theorem isOpen_U (hJc : Sh.IsCompactOpenSubgroupAt T J) : IsOpen (U p T J : Set (GA K N)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [U, Subgroup.coe_inf]
  exact isOpen_cong.inter hJc.isOpen

theorem compactInd_hasCompactSupport (hJ : J ≤ cong p K N) (hJc : Sh.IsCompactOpenSubgroupAt T J) {W : Rep.{0} R J} {f : GA K N → W}
    (hf : f ∈ compactIndMaximalTame p K N T J W) : HasCompactSupport f := by
  obtain ⟨-, C, hC, s⟩ := mem_compactIndMaximalTame.1 hf
  have hK : IsCompact ((fun q : GA K N × GA K N => q.1 * q.2⁻¹) '' (C ×ˢ (U p T J : Set (GA K N)))) :=
    (hC.prod (isCompact_U hJc)).image (continuous_fst.mul continuous_snd.inv)
  have : R1Space (GA K N) := @_root_.instR1Space _ _ (@IsTopologicalGroup.regularSpace _ _ _ {})
  refine HasCompactSupport.intro hK fun x hx => s x fun b hb hm => hx ⟨(x * b.1, b.1), ⟨hm, rel_mem_U hJ hb⟩, ?_⟩
  simp

theorem compactInd_map_funLeft_fg [IsNoetherianRing R] {W : Rep.{0} R J} [Module.Finite R W] :
    ((compactIndMaximalTame p K N T J W).map (LinearMap.funLeft R W (Subtype.val : U p T J → GA K N))).FG := by
  let q : U p T J → J := fun j => ⟨part T j.1, (mem_U.1 j.2).2⟩
  let φ : W →ₗ[R] (U p T J → W) := LinearMap.pi fun j => W.ρ (q j)⁻¹
  have hφ : (LinearMap.range φ).FG := by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map φ
  refine fg_le hφ ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨f 1, funext fun j => ?_⟩
  have hb : ((j.1, q j, (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R :=
    ⟨rfl, part_mem_cong Tᶜ (mem_U.1 j.2).1, rfl⟩
  have e := (mem_compactIndMaximalTame.1 hf).1 _ hb 1
  simp only [one_smul, one_mul] at e
  show W.ρ (q j)⁻¹ (f 1) = f j.1
  rw [← e]
  show (W.ρ (q j)⁻¹ * W.ρ (q j)) (f j.1) = f j.1
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

end cind

section valid
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {N : ℕ} {T : Set (Pl K)}
  {J : Subgroup (GA K N)} {R : Type} [CommRing R]

theorem valid_Y (X : Side p K) (W : Rep.{0} R J) : (CompactIndSystem X N T J W).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp
  ρ_mul _ _ _ := by ext; simp [mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h a m := h a fun F sh => m F fun v k => sh v (le k)
  sub_act _ _ _ h := compactInd_left_translate_mem h _
  null_act _ _ _ h _ m := h _ (ArtinAllFields.Cx.BorelIwasawa.inv_mul_mem_support_of_smul X m)

end valid

section zero
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (T : Set (Pl K)) {R : Type} [CommRing R]

theorem subsingleton_adelicGL_zero : Subsingleton (GA K 0) := ⟨fun _ _ => Units.ext (Matrix.ext fun i => i.elim0)⟩

theorem rationalGL_zero_eq_one (γ : GeneralLinearOver K 0) : γ = 1 := Units.ext (Matrix.ext fun i => i.elim0)

variable {J : Subgroup (GA K 0)} (X : Side p K) (W : Rep.{0} R J)

theorem null_zero {s : List (SubspaceFlagVertex K 0)} {a : GA K 0 → W} (h : a ∈ (CompactIndSystem X 0 T J W).null s) : a = 0 := by
  simp only [Side.sys_null, mem_vanish] at h
  funext y
  exact h y fun F _ => Or.inl ((Submodule.eq_bot_iff F).2 fun x _ => Subsingleton.elim x 0)

def η (s : List (SubspaceFlagVertex K 0)) : (GA K 0 → W) → (CompactIndSystem X 0 T J W).Ch :=
  if s = [] then fun _ => 0 else (CompactIndSystem X 0 T J W).of (default :: s)

theorem η_ne {s : List (SubspaceFlagVertex K 0)} (hs : s ≠ []) : η T X W s = (CompactIndSystem X 0 T J W).of (default :: s) := if_neg hs

theorem isCo_η : (CompactIndSystem X 0 T J W).IsCo (η T X W) where
  nil _ := by simp [η]
  lin s := by
    by_cases hs : s = []
    · rw [η, if_pos hs]; exact ⟨fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩
    · rw [η_ne T X W hs]; exact (Sys.isCo_of (CompactIndSystem X 0 T J W)).lin (default :: s)
  null s a _ h := by rw [null_zero T X W h]; by_cases hs : s = [] <;> simp [η, hs]
  inv γ s a _ _ := by
    obtain rfl := rationalGL_zero_eq_one γ
    have hmap : s.map ((CompactIndSystem X 0 T J W).act 1) = s :=
      (List.map_congr_left fun i _ => one_smul (GeneralLinearOver K 0) i).trans (List.map_id s)
    have hρ : (CompactIndSystem X 0 T J W).ρ 1 a = a := funext fun y => by
      show a ((X.emb 1)⁻¹ * y) = a y
      simp
    rw [hmap, hρ]

def hh : (CompactIndSystem X 0 T J W).Ch →ₗ[R] (CompactIndSystem X 0 T J W).Ch := (CompactIndSystem X 0 T J W).desc (η T X W)

def E : (CompactIndSystem X 0 T J W).Ch →ₗ[R] (CompactIndSystem X 0 T J W).Ch :=
  LinearMap.id - ((CompactIndSystem X 0 T J W).D ∘ₗ hh T X W + hh T X W ∘ₗ (CompactIndSystem X 0 T J W).D)

theorem E_of {s : List (SubspaceFlagVertex K 0)} {a : GA K 0 → W} (ha : a ∈ compactIndMaximalTame p K 0 T J W) :
    E T X W ((CompactIndSystem X 0 T J W).of s a) = if s.length = 1 then (CompactIndSystem X 0 T J W).of [default] a else 0 := by
  have v := valid_Y (T := T) X W
  rcases s with _ | ⟨x, t⟩
  · simp [E]
  · have h1 : hh T X W ((CompactIndSystem X 0 T J W).of (x :: t) a) = (CompactIndSystem X 0 T J W).of (default :: x :: t) a := by
      rw [hh, (isCo_η T X W).desc_of (s := x :: t) ha, η_ne T X W (List.cons_ne_nil x t)]
    have h2 : hh T X W ((CompactIndSystem X 0 T J W).D ((CompactIndSystem X 0 T J W).of (x :: t) a)) =
        ArtinSoluble.Z.K.cob (fun u => η T X W u a) (x :: t) := (isCo_η T X W).desc_d (s := x :: t) v ha
    have h3 : (CompactIndSystem X 0 T J W).D ((CompactIndSystem X 0 T J W).of (default :: x :: t) a) =
        ArtinSoluble.Z.K.cob (fun u => (CompactIndSystem X 0 T J W).of u a) (default :: x :: t) := v.d_of (s := default :: x :: t) ha
    simp only [E, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, h1, h2, h3]
    rw [ArtinSoluble.Z.K.cob_cons (c := fun u => (CompactIndSystem X 0 T J W).of u a)]
    rcases t with _ | ⟨y, t'⟩
    · simp [η, ArtinSoluble.Z.K.cob_cons]
    · have hc : ArtinSoluble.Z.K.cob (fun u => η T X W u a) (x :: y :: t') =
          ArtinSoluble.Z.K.cob (fun u => (CompactIndSystem X 0 T J W).of (default :: u) a) (x :: y :: t') := by
        refine ArtinSoluble.Z.K.cob_congr fun u _ hu => ?_
        have hu' : u ≠ [] := by rintro rfl; simp at hu
        rw [η_ne T X W hu']
      rw [hc, if_neg (by simp)]
      abel

def psi : (CompactIndSystem X 0 T J W).sub [default] →ₗ[R] (CompactIndSystem X 0 T J W).Ch := ((Sys.isCo_of (CompactIndSystem X 0 T J W)).lin [default]).lm

theorem E_mem_zero {z : (CompactIndSystem X 0 T J W).Ch} (hz : z ∈ DifferentialGrading.X (M := (CompactIndSystem X 0 T J W).Ch) 0) :
    E T X W z ∈ LinearMap.range (psi T X W) := by
  refine Sys.mem_of_deg (E T X W) (S := (LinearMap.range (psi T X W)).toAddSubgroup) (fun s a ha _ => ?_) hz
  rw [E_of T X W ha]
  split_ifs
  · exact ⟨⟨a, ha⟩, rfl⟩
  · exact zero_mem _

theorem E_mem_ne {k : ℤ} (hk : k ≠ 0) {z : (CompactIndSystem X 0 T J W).Ch} (hz : z ∈ DifferentialGrading.X (M := (CompactIndSystem X 0 T J W).Ch) k) :
    E T X W z = 0 := by
  refine AddSubgroup.mem_bot.1 (Sys.mem_of_deg (E T X W) (S := ⊥) (fun s a ha hl => ?_) hz)
  rw [E_of T X W ha, if_neg (by omega)]
  exact zero_mem _

theorem compactIndMaximalTame_zero_fg [IsNoetherianRing R] [Module.Finite R W] : (compactIndMaximalTame p K 0 T J W).FG := by
  have := subsingleton_adelicGL_zero (K := K)
  let φ : W →ₗ[R] (GA K 0 → W) := LinearMap.pi fun _ => LinearMap.id
  have hφ : (LinearMap.range φ).FG := by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map φ
  refine fg_le hφ fun f _ => ⟨f 1, funext fun g => ?_⟩
  rw [Subsingleton.elim g 1]; rfl

theorem w3_zero [IsNoetherianRing R] [Module.Finite R W] (k : ℤ) :
    ∃ s : Finset (CompactIndSystem X 0 T J W).Ch, (∀ z ∈ s, z ∈ DifferentialGrading.X k ∧ d z = 0) ∧ ∀ z ∈ DifferentialGrading.X k, d z = 0 →
      ∃ (c : (CompactIndSystem X 0 T J W).Ch → R) (y : (CompactIndSystem X 0 T J W).Ch), z = ∑ i ∈ s, c i • i + d y := by
  have split : ∀ z : (CompactIndSystem X 0 T J W).Ch, d z = 0 → z = E T X W z + d (hh T X W z) := by
    intro z hz
    have hD : (CompactIndSystem X 0 T J W).D z = 0 := hz
    simp only [E, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hD, map_zero,
      add_zero, Sys.D_apply]
    abel
  by_cases hk : k = 0
  · subst hk
    have : Module.Finite R ((CompactIndSystem X 0 T J W).sub [default]) :=
      (Module.Finite.iff_fg (N := (CompactIndSystem X 0 T J W).sub [default])).2 (compactIndMaximalTame_zero_fg T W)
    have hfg : (LinearMap.range (psi T X W)).FG := by
      rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
    obtain ⟨G, hG⟩ := hfg
    refine ⟨G, fun z hz => ?_, fun z hz hd => ?_⟩
    · have hz' : z ∈ LinearMap.range (psi T X W) := by rw [← hG]; exact Submodule.subset_span hz
      obtain ⟨⟨a, ha⟩, rfl⟩ := hz'
      show (CompactIndSystem X 0 T J W).of [default] a ∈ DifferentialGrading.X 0 ∧ d ((CompactIndSystem X 0 T J W).of [default] a) = 0
      refine ⟨Sys.of_mem (by simp), ?_⟩
      rw [(valid_Y (T := T) X W).d_of ha]
      simp [ArtinSoluble.Z.K.cob_cons]
    · have hE : E T X W z ∈ Submodule.span R (↑G : Set (CompactIndSystem X 0 T J W).Ch) := by rw [hG]; exact E_mem_zero T X W hz
      obtain ⟨c, hc⟩ := (Submodule.mem_span_finset (R := R)).1 hE
      have hc' : ∑ i ∈ G, c i • i = E T X W z := by first | exact hc | exact hc.2
      exact ⟨c, hh T X W z, by rw [hc']; exact split z hd⟩
  · refine ⟨∅, by simp, fun z hz hd => ⟨0, hh T X W z, ?_⟩⟩
    rw [Finset.sum_empty, zero_add]
    have := split z hd
    rwa [E_mem_ne T X W hk hz, zero_add] at this

end zero

theorem exists_finite_cycles_spanning_homology (hF : FiniteArithW) {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
    {R : Type} [CommRing R] [IsNoetherianRing R] {T : Set (Pl K)} {J : Subgroup (GA K N)} (hJc : Sh.IsCompactOpenSubgroupAt T J)
    (hJ : J ≤ cong p K N) (W : Rep.{0} R J) [Module.Finite R W] (k : ℤ) (hN : N ≠ 0) :
    ∃ s : Finset (CompactIndSystem X N T J W).Ch, (∀ z ∈ s, z ∈ DifferentialGrading.X k ∧ d z = 0) ∧ ∀ z ∈ DifferentialGrading.X k, d z = 0 →
      ∃ (c : (CompactIndSystem X N T J W).Ch → R) (y : (CompactIndSystem X N T J W).Ch), z = ∑ i ∈ s, c i • i + d y := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨L, hL, hcyc⟩ := hF p N K X R W (U p T J) (isOpen_U hJc) inf_le_left (compactIndMaximalTame p K N T J W)
    (fun f hf g => compactInd_left_translate_mem hf g) (fun f hf => compactInd_indicator_mem hJ hf) (fun f hf => compactInd_hasCompactSupport hJ hJc hf) compactInd_map_funLeft_fg k
  obtain ⟨s, hs, hcov⟩ := fin_cover (CompactIndSystem X N T J W).D {z | z ∈ DifferentialGrading.X k ∧ d z = 0} L hL
    fun z hz => hcyc z hz.1 hz.2
  exact ⟨s, fun z hz => hs hz, fun z hz hd => hcov z ⟨hz, hd⟩⟩

end CongruenceChainFiniteness

theorem w3Arith_holds : W3Arith := by
  intro hF
  unfold W3c
  intro p N _ K _ _ X R _ _ T _ J hJc hJ W _ k
  rcases eq_or_ne N 0 with rfl | hN
  · exact CongruenceChainFiniteness.w3_zero T X W k
  · exact CongruenceChainFiniteness.exists_finite_cycles_spanning_homology hF X hJc hJ W k hN

end ThetaMeasures.EfAuto.CharacteristicZeroChains
