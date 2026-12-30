import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.L2Derivatives
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
namespace FunctionRepresentationPassage
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_infA_iff_infAt (π : Cusp K (Fin n))
    (hJ : (∀ w, JOk (jR w) π) ∧ ∀ w, JOk (jC w) π ∧ JOk ((jC w).comp (cj n)) π) (τ : K →+* ℂ) :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜) (j : GLFin n 𝕜 →* GK K n), JOk j π ∧
      ∀ φ l, HasInfCharProductModel τ φ l ↔ InfAt j φ l := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · exact ⟨ℝ, inferInstance, jR ⟨_, h⟩, hJ.1 _, fun φ l => by simp only [HasInfCharProductModel, dif_pos h]⟩
  · by_cases h' : τ = (InfinitePlace.mk τ).embedding
    · exact ⟨ℂ, inferInstance, jC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩, (hJ.2 _).1,
        fun φ l => by simp only [HasInfCharProductModel, dif_neg h]; rw [if_pos h']⟩
    · exact ⟨ℂ, inferInstance, (jC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).comp (cj n),
        (hJ.2 _).2, fun φ l => by simp only [HasInfCharProductModel, dif_neg h]; rw [if_neg h']⟩

theorem bind_sum {α β : Type} (S : Multiset α) (g : α → Multiset β) :
    S.bind g = ∑ i : Fin S.toList.length, g S.toList[i.1] := by
  rw [Fin.sum_univ_fun_getElem]
  conv_lhs => rw [← Multiset.coe_toList S]
  simp only [Multiset.bind, Multiset.join, Multiset.map_coe, Multiset.sum_coe]
end FunctionRepresentationPassage

theorem asD : FunctionToRepresentationDescent := by
  intro iA iB iC iE s1 s2 fV jA hF cc wk sf st dI K _ _ f
  obtain ⟨e, he⟩ := iA K f.n
  obtain ⟨-, hjF, -⟩ := iB K f.n e he
  let ph : GK K f.n → ℂ := fun x => f.φ (e.symm x)
  have hc : ∀ g, ph (e g) = f.φ g := fun g => by simp [ph]
  have hfun : (fun g => ph (e g)) = f.φ := funext hc
  have hcb : Cb ph := iC iB K f.n e ph he (by rw [hfun]; exact f.cusp)
  obtain ⟨π, μ, D, hPr, ψ, hψ, hne⟩ := s1 K f.n ph f.pos hcb
  obtain ⟨B, hS, hB⟩ := s2 K f.n ph π μ D f.pos hcb hPr
  have hex : ∃ ψ ∈ π.fin, B ph ψ ≠ 0 := ⟨ψ, hψ, by rw [hB ψ hψ.1]; exact hne⟩
  refine ⟨π, ?_, ?_⟩
  · obtain ⟨-, -, -, s, h0, h1, -⟩ := hPr
    exact ⟨s, h0, h1⟩
  unfold Link
  refine ⟨fun v hv => ?_, fun τ l hI => ?_⟩
  · have key : ∀ k g, ph (e g * finitePlaceEmbeddingGL v k) = f.φ (g * finitePlaceEmbedding v k) := fun k g => by
      rw [← hjF v k, ← map_mul, hc]
    have hset : {k | rt (finitePlaceEmbeddingGL v k) ph = ph} = {k | ∀ g, f.φ (g * finitePlaceEmbedding v k) = f.φ g} := by
      ext k
      constructor
      · intro h g
        exact (key k g).symm.trans ((congrFun h (e g)).trans (hc g))
      · intro h
        funext x
        obtain ⟨g, rfl⟩ := e.surjective x
        exact (key k g).trans ((h g).trans (hc g).symm)
    obtain ⟨y, hy, hA⟩ := fV K f.n ph π B v hS hex (by rw [hset]; exact hv)
    refine ⟨y, hy, ?_⟩
    intro ι _ c g h
    refine hA ι c g ?_
    funext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [Finset.sum_apply, Pi.zero_apply, ← h x]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (key (g i) x)
  · obtain ⟨𝕜, _, j, hj, hi⟩ := FunctionRepresentationPassage.exists_infA_iff_infAt π (jA K f.n π) τ
    have hIA : HasInfCharProductModel τ ph l := (iE iB K f.n e ph τ l he).1 (by rw [hfun]; exact hI)
    exact (dI cc wk sf st K f.n ph π B 𝕜 j l (π.inf τ) hS hex hj ((hi _ _).1 hIA)
      fun ψ hψ => (hi _ _).1 (hF K f.n π ψ hψ τ)).symm

theorem asU : AsU := by
  intro iA iB sD iD iE bd hL sU uV uH hF K _ _ π
  obtain ⟨⟨n, p⟩, hn, hU⟩ := π
  obtain ⟨ψ, hψ, h0, hk⟩ := uV K n p
  have hcb := bd K n p hn hU ψ hψ h0
  obtain ⟨e, he⟩ := iA K n
  obtain ⟨-, hjF, -⟩ := iB K n e he
  refine ⟨⟨n, hn, fun g => ψ (e g), iD iB sD K n e ψ he hcb⟩, rfl, ?_, ?_⟩
  · intro v hs
    obtain ⟨hK, -, -, -⟩ := hL K n v
    obtain ⟨-, -, hsph, hsat⟩ := sU K n p v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have : Sat v (fun g => ψ (e g)) (satR p v) := by
      refine And.intro ?_ (And.intro ?_ ?_)
      · rw [hsat α hα]; simp
      · intro k hk' g
        show ψ (e (g * finitePlaceEmbedding v k)) = ψ (e g)
        rw [map_mul, hjF]
        exact congrFun (hk v hs k (hK ▸ hk')) (e g)
      · intro ϖ hϖ i hi g
        have h := uH hL sU K n p v α hα ψ hψ (hk v hs) ϖ hϖ i hi (e g)
        rw [hsat α hα]
        simp only [hecke, map_mul, hjF]
        exact h
    exact this
  · intro τ
    exact (iE iB K n e ψ τ _ he).2 (hF K n p ψ hψ τ)

theorem asDn : AsDn := by
  intro dn hL sU lD jE K _ _ f
  obtain ⟨π, hU, hl⟩ := dn K f
  have hd := fun v => lD hL sU K f.n f.φ π v hl
  have hI := hl.2
  refine ⟨⟨⟨f.n, π⟩, f.pos, hU⟩, rfl, fun v a h => (hd v).1 a h, hI, fun v h => (hd v).2.1 h,
    fun hT => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT
  unfold Form.Bounds
  refine ⟨fun v a h z hz => ?_, fun v i c hi hi' h => ?_, fun τ l h z hz => ?_⟩
  · obtain ⟨hs, ha⟩ := (hd v).1 a h
    exact (h1 v hs).2 z (by show z ∈ satR π v; rw [ha]; exact hz)
  · exact jE K f.n v _ (sU K f.n π v).1.1 (h2 v) i c hi hi' ((hd v).2.2 i c h)
  · exact h3 τ z (by show z ∈ π.inf τ; rw [hI τ l h]; exact hz)

theorem upS : UpS := by
  intro hU K _ _ S
  choose F hFn hFs hFi using hU K
  refine ⟨⟨S.toList.length, fun i => F S.toList[i.1].1, fun i => S.toList[i.1].2⟩, ?_, ?_, ?_⟩
  · intro hS i
    exact hS _ (Multiset.mem_toList.1 (List.getElem_mem _))
  · rintro v a ⟨h1, h2⟩
    refine ⟨fun i => sat S.toList[i.1].1 v,
      fun i => hFs _ v (h1 _ (Multiset.mem_toList.1 (List.getElem_mem _))), ?_⟩
    rw [h2]
    exact FunctionRepresentationPassage.bind_sum S _
  · intro τ
    exact ⟨fun i => inf S.toList[i.1].1 τ, fun i => hFi _ τ, FunctionRepresentationPassage.bind_sum S _⟩
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeCosetSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)

theorem vieta {s t : Multiset ℂ} (hs : s.card = t.card) (h : ∀ i ≤ s.card, s.esymm i = t.esymm i) : s = t := by
  have e : (s.map fun r => Polynomial.X + Polynomial.C r).prod = (t.map fun r => Polynomial.X + Polynomial.C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ← hs]
    exact Finset.sum_congr rfl fun j hj => by
      rw [h j (by simpa [Nat.lt_succ_iff] using hj)]
  have key : ∀ u : Multiset ℂ, (u.map fun r => Polynomial.X + Polynomial.C r).prod.roots = u.map Neg.neg := fun u => by
    have := Polynomial.roots_multiset_prod_X_sub_C (u.map Neg.neg)
    rw [Multiset.map_map] at this
    simpa [Function.comp_def, sub_neg_eq_add] using this
  have e2 := congrArg Polynomial.roots e
  rw [key, key] at e2
  have := congrArg (Multiset.map Neg.neg) e2
  simpa [Multiset.map_map, Function.comp_def] using this

section grp
variable {H : Type} [Group H] {U : Subgroup H} {g t k1 k2 : H} {J : Finset H}

theorem sm (k : U) (x : H) : k • (QuotientGroup.mk x : H ⧸ U) = QuotientGroup.mk (k.1 * x) := rfl

theorem orbit_eq (h1 : k1 ∈ U) (h2 : k2 ∈ U) (e : g = k1 * t * k2) (hJ : DefiniteUnitaryGroup.IsReps U t J) :
    MulAction.orbit U (g : H ⧸ U) = ↑(J.image fun x : H => (QuotientGroup.mk x : H ⧸ U)) := by
  ext c
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨j, ⟨hj, hj2⟩, -⟩ := hJ.2 (k.1 * k1) (U.mul_mem k.2 h1) k2 h2
    refine ⟨j, hj, ?_⟩
    rw [sm, QuotientGroup.eq, e]
    simpa [mul_assoc] using hj2
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := hJ.1 j hj
    refine ⟨⟨u * k1⁻¹, U.mul_mem hu (U.inv_mem h1)⟩, ?_⟩
    rw [sm, QuotientGroup.eq, e]
    have : (u * k1⁻¹ * (k1 * t * k2))⁻¹ * (u * t * w) = k2⁻¹ * w := by group
    rw [this]; exact U.mul_mem (U.inv_mem h2) hw

theorem inj_on (hJ : DefiniteUnitaryGroup.IsReps U t J) : Set.InjOn (fun x : H => (QuotientGroup.mk x : H ⧸ U)) (J : Set H) := by
  intro a ha b hb e
  obtain ⟨u, hu, w, hw, ea⟩ := hJ.1 a ha
  obtain ⟨j, -, h⟩ := hJ.2 u hu w hw
  have h0 : a⁻¹ * (u * t * w) ∈ U := by rw [← ea]; simp
  have h3 : b⁻¹ * (u * t * w) ∈ U := by
    have := QuotientGroup.eq.1 e.symm
    rw [← ea]; exact this
  exact (h a ⟨ha, h0⟩).trans (h b ⟨hb, h3⟩).symm

theorem orbit_sum {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) {y : V}
    (hy : ∀ k ∈ U, ρ k y = y) (h1 : k1 ∈ U) (h2 : k2 ∈ U) (e : g = k1 * t * k2) (hJ : DefiniteUnitaryGroup.IsReps U t J) :
    ∑ᶠ h ∈ MulAction.orbit U (g : H ⧸ U), ρ h.out y = ∑ x ∈ J, ρ x y := by
  rw [orbit_eq h1 h2 e hJ, finsum_mem_coe_finset, Finset.sum_image (inj_on hJ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : x⁻¹ * (x : H ⧸ U).out ∈ U := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have e2 : (x : H ⧸ U).out = x * (x⁻¹ * (x : H ⧸ U).out) := by group
  rw [e2, map_mul, Module.End.mul_apply, hy _ this]
end grp

section ann
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {y : ρ.Y}

theorem ann_sum (ha : Ann φ v ρ y) {T : Type} (s : Finset T) (g : T → GLv (Fin n) v) (C : ℂ)
    (h : ∀ x, ∑ t ∈ s, φ (x * finitePlaceEmbedding v (g t)) = C * φ x) : ∑ t ∈ s, ρ.π (g t) y = C • y := by
  have := ha (Option s) (fun o => o.elim (-C) fun _ => 1) (fun o => o.elim 1 fun t => g t.1) fun x => by
    rw [Fintype.sum_option]
    simp only [Option.elim, one_mul, map_one, mul_one]
    rw [Finset.sum_coe_sort s fun t => φ (x * finitePlaceEmbedding v (g t)), h]; ring
  rw [Fintype.sum_option] at this
  simp only [Option.elim, one_smul, map_one, Module.End.one_apply] at this
  rw [Finset.sum_coe_sort s fun t => ρ.π (g t) y] at this
  rw [neg_smul] at this
  exact (neg_add_eq_zero.1 this).symm
end ann
end HeckeCosetSatake
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeCosetSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {y : ρ.Y}

theorem ann_one (ha : Ann φ v ρ y) (g : GLv (Fin n) v) (h : ∀ x, φ (x * finitePlaceEmbedding v g) = φ x) : ρ.π g y = y := by
  have := ann_sum ha {g} id 1 fun x => by simpa using h x
  simpa using this

theorem uni_rad {i : ℕ} (c : Fin n) (hc : i = c.val + 1) (x : Blk n i → AdelicSymplecticBasics.Fv K v) :
    (uni x : GLv (Fin n) v) ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv K v) := by
  refine Subgroup.subset_closure fun a b h => ?_
  show (1 + blk x : Matrix _ _ _) a b = _
  have : ¬ (a.val < i ∧ i ≤ b.val) := by
    rintro ⟨h1, h2⟩
    have a1 : a ≤ c := Fin.le_def.2 (by omega)
    have a2 : ¬ b ≤ c := fun e => by have := Fin.le_def.1 e; omega
    simp [a1, a2] at h
  simp [blk, this]

theorem supercuspidal_of_supercuspidal_function (hg : ρ.Good) (hy : y ≠ 0) (ha : Ann φ v ρ y) (hs : IsSupercuspidalFormAt v φ) : AutomorphicRepresentationsGL.SCusp ρ := by
  intro c hc z
  obtain ⟨b, hb⟩ := hc
  set W := Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv K v), ∃ y',
    x = ρ.π u y' - y'} with hW
  have mem : ∀ h : GLv (Fin n) v, ρ.π h y ∈ W := fun h => by
    have h0 : 0 < c.val + 1 := by omega
    have h1 : c.val + 1 < n := by have := Fin.lt_def.1 hb; have := b.2; omega
    obtain ⟨s, ne, hs0⟩ := hs.2 (c.val + 1) h0 h1 h
    have e := ann_sum ha s (fun x => uni x * h) 0 fun x => by simpa using hs0 x
    have e2 : (s.card : ℂ) • ρ.π h y = ∑ x ∈ s, (ρ.π h y - ρ.π (uni x) (ρ.π h y)) := by
      have : ∑ x ∈ s, ρ.π (uni x) (ρ.π h y) = 0 := by
        simpa [map_mul, Module.End.mul_apply] using e
      rw [Finset.sum_sub_distrib, this]; simp [Nat.cast_smul_eq_nsmul]
    have c0 : (s.card : ℂ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
    have : ρ.π h y = (s.card : ℂ)⁻¹ • ∑ x ∈ s, (ρ.π h y - ρ.π (uni x) (ρ.π h y)) := by
      rw [← e2, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [this]
    refine W.smul_mem _ (W.sum_mem fun x _ => ?_)
    rw [← neg_sub]
    exact W.neg_mem (Submodule.subset_span ⟨_, uni_rad c rfl x, _, rfl⟩)
  let S : Submodule ℂ ρ.Y := Submodule.span ℂ (Set.range fun h : GLv (Fin n) v => ρ.π h y)
  have inv : ∀ h, ∀ ξ ∈ S, ρ.π h ξ ∈ S := fun h ξ hξ => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hξ
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨h * g, by simp [map_mul, Module.End.mul_apply]⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
    · intro t a _ ha; rw [map_smul]; exact S.smul_mem _ ha
  have top : S = ⊤ := (hg.2.2 S inv).resolve_left fun e => hy (by
    have : y ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this; simpa using this)
  have le : S ≤ W := Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact mem h)
  exact le (top ▸ Submodule.mem_top)

theorem open_of {U : Subgroup (GLv (Fin n) v)} (hU : IsOpen (U : Set (GLv (Fin n) v)))
    (h : ∀ k ∈ U, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) : IsOpen {k : GLv (Fin n) v | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} := by
  let S : Subgroup (GLv (Fin n) v) :=
    { carrier := {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := S) h hU
end HeckeCosetSatake

theorem HeckeCosetSatake.locD0 : LinkedFormLocalComparison := fun hk hu K _ _ n φ π v hl => by
  obtain ⟨hko, hop, ⟨ϖ₀, hϖ₀⟩, hh⟩ := hk K n v
  obtain ⟨hg, -, hsph, hsat⟩ := hu K n π v
  refine ⟨fun a ha => ?_, fun hs => ?_, fun i c hc => ?_⟩
  · obtain ⟨y, y0, hy⟩ := hl.1 v (HeckeCosetSatake.open_of hop ha.2.1)
    have fix : ∀ k ∈ KO v n, (π.loc v).π k y = y := fun k hk => HeckeCosetSatake.ann_one hy k (ha.2.1 k hk)
    have sp : (π.loc v).Sph := ⟨y, y0, fun k h => fix k (hko ▸ h)⟩
    refine ⟨sp, ?_⟩
    obtain ⟨α, hα⟩ := hsph.1 sp
    rw [hsat α hα]
    refine HeckeCosetSatake.vieta (by simp [ha.1]) fun i hi => ?_
    have hi' : i ≤ n := by simpa using hi
    obtain ⟨hf, he⟩ := hh ϖ₀ hϖ₀ i hi'
    have e1 := he _ α y hα fix
    have e2 : ∑ h ∈ hf.toFinset, (π.loc v).π h.out y = ((√(q v) ^ (i * (n - i)) : ℝ) * a.esymm i : ℂ) • y :=
      HeckeCosetSatake.ann_sum hy hf.toFinset _ _ fun x => by
        have := ha.2.2 ϖ₀ hϖ₀ i hi' x
        rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this
        simpa using this
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, e2] at e1
    have e3 : (((√(q v) ^ (i * (n - i)) : ℝ) : ℂ) * ((AutomorphicRepresentationsGL.ms α).esymm i - a.esymm i)) • y = 0 := by
      rw [mul_sub, sub_smul, sub_eq_zero]; push_cast at e1 ⊢; exact e1.symm
    have q0 : ((√(q v) ^ (i * (n - i)) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
      exact_mod_cast (pow_pos (Real.sqrt_pos.2 this) _).ne'
    have := (smul_eq_zero.1 e3).resolve_right y0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left q0)
  · obtain ⟨y, y0, hy⟩ := hl.1 v hs.1
    exact HeckeCosetSatake.supercuspidal_of_supercuspidal_function hg y0 hy hs
  · obtain ⟨y, y0, hy⟩ := hl.1 v hc.1
    obtain ⟨ϖ, hϖ, hb⟩ := hc.2.2
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    have := Fintype.ofFinite (Blk n i → 𝓞 K ⧸ v.asIdeal)
    refine ⟨y, y0, fun x => HeckeCosetSatake.ann_one hy _ (hc.2.1 x), ϖ, hϖ, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    exact HeckeCosetSatake.ann_sum hy Finset.univ _ _ fun x => by
      have := hb x
      rwa [finsum_eq_sum_of_fintype] at this
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld Qb Zb)
open WeilDeligneTheory (ptV)
namespace Ba

theorem firstExponents_add (a b : Multiset (ℤ × ℂ)) : pz (a + b) = pz a + pz b := by simp [pz]
theorem secondExponents_add (a b : Multiset (ℤ × ℂ)) : antiholomorphicExponents (a + b) = antiholomorphicExponents a + antiholomorphicExponents b := by simp [antiholomorphicExponents]
theorem restrictRealComplex_add (a b : Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (a + b) = restrictRealParameterToComplex a + restrictRealParameterToComplex b := by simp [restrictRealParameterToComplex]
theorem firstExponents_bind {ι : Type} (S : Multiset ι) (f : ι → Multiset (ℤ × ℂ)) :
    pz (S.bind f) = S.bind fun p => pz (f p) := by
  simp only [pz, Multiset.map_bind]
theorem secondExponents_bind {ι : Type} (S : Multiset ι) (f : ι → Multiset (ℤ × ℂ)) :
    antiholomorphicExponents (S.bind f) = S.bind fun p => antiholomorphicExponents (f p) := by
  simp only [antiholomorphicExponents, Multiset.map_bind]
theorem restrictRealComplex_bind {ι : Type} (S : Multiset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    restrictRealParameterToComplex (S.bind f) = S.bind fun p => restrictRealParameterToComplex (f p) := by
  simp only [restrictRealParameterToComplex, Multiset.bind_assoc]
theorem firstExponents_shift (x : ℝ) (φ : Multiset (ℤ × ℂ)) :
    pz (φ.map fun a => (a.1, a.2 + (x : ℂ))) = (pz φ).map fun z => z + (x : ℂ) := by
  simp only [pz, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun a _ => by ring
theorem secondExponents_shift (x : ℝ) (φ : Multiset (ℤ × ℂ)) :
    antiholomorphicExponents (φ.map fun a => (a.1, a.2 + (x : ℂ))) = (antiholomorphicExponents φ).map fun z => z + (x : ℂ) := by
  simp only [antiholomorphicExponents, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun a _ => by ring
theorem restrictRealComplex_shift (x : ℝ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    restrictRealParameterToComplex (φ.map fun a => (a.1, a.2 + x)) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + (x : ℂ)) := by
  simp only [restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨a | a, u⟩
  · simp; ring
  · simp
    rw [show ((u : ℂ) + x + a.2 * Complex.I) = u + a.2 * Complex.I + x by ring]
theorem multiset_pair_eq_of_swap (x y x' y' : ℂ) (h1 : x = y') (h2 : y = x') : x ::ₘ ({y} : Multiset ℂ) = x' ::ₘ {y'} := by
  subst h1 h2; exact Multiset.pair_comm _ _
theorem multiset_pair_congr (x y x' y' : ℂ) (h1 : x = x') (h2 : y = y') : x ::ₘ ({y} : Multiset ℂ) = x' ::ₘ {y'} := by
  subst h1 h2; rfl
theorem pz_resRC_eq_qz_resRC (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : pz (restrictRealParameterToComplex φ) = antiholomorphicExponents (restrictRealParameterToComplex φ) := by
  simp only [restrictRealParameterToComplex, pz, antiholomorphicExponents, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨a | a, u⟩
  · simp
  · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    exact multiset_pair_eq_of_swap _ _ _ _ (by push_cast; ring) (by push_cast; ring)
theorem pz_resRC_map_D_eq_pair (a : ℤ × ℂ) : pz (restrictRealParameterToComplex ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re))) =
    {a.2 + (a.1 : ℂ) / 2, a.2 - (a.1 : ℂ) / 2} := by
  obtain ⟨j, u⟩ := a
  have hu : (u.re : ℂ) + (u.im : ℂ) * Complex.I = u := Complex.re_add_im u
  by_cases hj : j = 0
  · subst hj
    simp [SymmetricPowerDeduction.RI.D, restrictRealParameterToComplex, pz, hu]
  · have hp : 0 < j.natAbs := Int.natAbs_pos.2 hj
    simp only [SymmetricPowerDeduction.RI.D, dif_pos hp, restrictRealParameterToComplex, pz, Multiset.map_singleton, Multiset.singleton_bind,
      Multiset.insert_eq_cons, Multiset.map_cons, hu, PNat.mk_coe]
    have hc : ((j.natAbs : ℤ) : ℂ) = j ∨ ((j.natAbs : ℤ) : ℂ) = -j := by
      rcases Int.natAbs_eq j with e | e
      · left; rw [← e]
      · right
        have : (j.natAbs : ℤ) = -j := by linarith
        rw [this]; push_cast; rfl
    rw [Int.cast_neg]
    rcases hc with h | h <;> rw [h]
    · exact multiset_pair_congr _ _ _ _ (by ring) (by ring)
    · exact multiset_pair_eq_of_swap _ _ _ _ (by ring) (by ring)
theorem pz_resRC_weilInductionComplexReal (φ : Multiset (ℤ × ℂ)) : pz (restrictRealParameterToComplex (weilInductionComplexReal φ)) = pz φ + antiholomorphicExponents φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [weilInductionComplexReal, restrictRealParameterToComplex, pz, antiholomorphicExponents]
  | cons a s ih =>
    have h : weilInductionComplexReal (a ::ₘ s) = _ + weilInductionComplexReal s := Multiset.cons_bind _ _ _
    rw [h, restrictRealComplex_add, firstExponents_add, ih, pz_resRC_map_D_eq_pair]
    simp only [pz, antiholomorphicExponents, Multiset.map_cons, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons,
      Multiset.singleton_add]
    exact Multiset.cons_swap _ _ _
theorem sat_shift (l : SymmetricPowerDeduction.Loc) (hq : 0 < l.q) (x : ℝ) (φ : l.Par) :
    SymmetricPowerDeduction.Loc.sat (SymmetricPowerDeduction.Loc.shift x φ) = (SymmetricPowerDeduction.Loc.sat φ).map fun z : ℂ => z * (l.q ^ (-x) : ℝ) := by
  simp only [SymmetricPowerDeduction.Loc.sat, SymmetricPowerDeduction.Loc.shift, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a _ => ?_
  have h0 : (l.q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ h0, Complex.ofReal_cpow hq.le]
  push_cast; ring
theorem sat_bind (l : SymmetricPowerDeduction.Loc) {ι : Type} (S : Multiset ι) (f : ι → l.Par) :
    SymmetricPowerDeduction.Loc.sat (S.bind f) = S.bind fun p => SymmetricPowerDeduction.Loc.sat (f p) := Multiset.map_bind _ _ _
theorem q_eq (k : Fld) [NumberField k] (v : Pl k) : ((ptV k v).q : ℝ) = q v := (ClassFieldsTheory.H.residueCard_cast_eq (ptV k v)).trans rfl
theorem inf_re {K : Type} [Field K] [NumberField K] (π : UC K) (τ : K →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) :
    inf π τ = pz (restrictRealParameterToComplex (π.1.2.parR ⟨_, h⟩)) := dif_pos h
theorem inf_co {K : Type} [Field K] [NumberField K] (π : UC K) (τ : K →+* ℂ) (h : (InfinitePlace.mk τ).IsComplex) :
    inf π τ = if τ = (InfinitePlace.mk τ).embedding then pz (π.1.2.parC ⟨_, h⟩) else antiholomorphicExponents (π.1.2.parC ⟨_, h⟩) :=
  dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 h)

theorem pz_resRC_finset_sum {ι : Type} (s : Finset ι) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    pz (restrictRealParameterToComplex (∑ i ∈ s, f i)) = ∑ i ∈ s, pz (restrictRealParameterToComplex (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [pz, restrictRealParameterToComplex]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, restrictRealComplex_add, firstExponents_add, ih]
theorem inf_of {K : Type} [Field K] [NumberField K] (π : UC K) (τ : K →+* ℂ) (w : RP K)
    (e : InfinitePlace.mk τ = w.1) : inf π τ = pz (restrictRealParameterToComplex (π.1.2.parR w)) := by
  obtain ⟨w, hw⟩ := w
  simp only at e
  subst e
  exact inf_re π τ hw
theorem infinityType_complexPlace {K : Type} [Field K] [NumberField K] (π : UC K) (τ : K →+* ℂ) (w : CP K)
    (e : InfinitePlace.mk τ = w.1) :
    inf π τ = if τ = w.1.embedding then pz (π.1.2.parC w) else antiholomorphicExponents (π.1.2.parC w) := by
  obtain ⟨w, hw⟩ := w
  simp only at e
  subst e
  exact inf_co π τ hw
end Ba
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld Qb Zb)
open WeilDeligneTheory (ptV)
namespace Ba

open NumberField.InfinitePlace in
theorem sum_emb {F K : Type} [Field F] [Field K] [NumberField K] (i : F →+* K) (τ : F →+* ℂ)
    (hτ : ComplexEmbedding.IsReal τ) {M : Type} [AddCommMonoid M] (f : (K →+* ℂ) → M) :
    ∑ τ' : K →+* ℂ with τ'.comp i = τ, f τ' =
      ∑ w : RP K with w.1.comap i = mk τ, f w.1.embedding +
      ∑ w : CP K with w.1.comap i = mk τ, (f w.1.embedding + f (ComplexEmbedding.conjugate w.1.embedding)) := by
  have cc : ∀ φ : K →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := fun φ => star_star φ
  have cc' : ∀ φ : F →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := fun φ => star_star φ
  have hk : ∀ τ' : K →+* ℂ, τ'.comp i = τ ↔ (mk τ').comap i = mk τ := fun τ' => by
    rw [comap_mk]
    constructor
    · intro e; rw [e]
    · intro e
      rcases mk_eq_iff.1 e with e | e
      · exact e
      · rw [← cc' (τ'.comp i), e]
        exact ComplexEmbedding.isReal_iff.1 hτ
  have hc : ∀ w : CP K, ¬ ComplexEmbedding.conjugate w.1.embedding = w.1.embedding := fun w e =>
    (not_isReal_iff_isComplex.2 w.2) (isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
  have h1 : ∑ w : RP K with w.1.comap i = mk τ, f w.1.embedding =
      ∑ τ' ∈ (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp i = τ).filter (fun τ' : K →+* ℂ => (InfinitePlace.mk τ').IsReal), f τ' := by
    refine Finset.sum_bij (fun w _ => w.1.embedding) (fun w hw => ?_) (fun a _ b _ e => ?_) (fun b hb => ?_)
      (fun _ _ => rfl)
    · have hw' := (Finset.mem_filter.1 hw).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_embedding, hk]
      exact ⟨hw', w.2⟩
    · exact Subtype.ext (by rw [← mk_embedding a.1, e, mk_embedding])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hb
      exact ⟨⟨_, hb.2⟩, by simpa using hb.1, embedding_mk_eq_of_isReal (isReal_mk_iff.1 hb.2)⟩
  have h2 : ∑ w : CP K with w.1.comap i = mk τ, f w.1.embedding =
      ∑ τ' ∈ ((Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp i = τ).filter (fun τ' : K →+* ℂ => ¬ (InfinitePlace.mk τ').IsReal)).filter
        (fun τ' : K →+* ℂ => τ' = (InfinitePlace.mk τ').embedding), f τ' := by
    refine Finset.sum_bij (fun w _ => w.1.embedding) (fun w hw => ?_) (fun a _ b _ e => ?_) (fun b hb => ?_)
      (fun _ _ => rfl)
    · have hw' := (Finset.mem_filter.1 hw).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_embedding, hk]
      exact ⟨⟨hw', not_isReal_iff_isComplex.2 w.2⟩, trivial⟩
    · exact Subtype.ext (by rw [← mk_embedding a.1, e, mk_embedding])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hb
      exact ⟨⟨_, not_isReal_iff_isComplex.1 hb.1.2⟩, by simpa using hb.1.1, hb.2.symm⟩
  have h3 : ∑ w : CP K with w.1.comap i = mk τ, f (ComplexEmbedding.conjugate w.1.embedding) =
      ∑ τ' ∈ ((Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp i = τ).filter (fun τ' : K →+* ℂ => ¬ (InfinitePlace.mk τ').IsReal)).filter
        (fun τ' : K →+* ℂ => ¬ τ' = (InfinitePlace.mk τ').embedding), f τ' := by
    refine Finset.sum_bij (fun w _ => ComplexEmbedding.conjugate w.1.embedding) (fun w hw => ?_)
      (fun a _ b _ e => ?_) (fun b hb => ?_) (fun _ _ => rfl)
    · have hw' := (Finset.mem_filter.1 hw).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_conjugate_eq, mk_embedding, hk]
      exact ⟨⟨hw', not_isReal_iff_isComplex.2 w.2⟩, hc w⟩
    · exact Subtype.ext (by rw [← mk_embedding a.1, ← mk_conjugate_eq, e, mk_conjugate_eq, mk_embedding])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk] at hb
      refine ⟨⟨_, not_isReal_iff_isComplex.1 hb.1.2⟩, by simpa using hb.1.1, ?_⟩
      rcases embedding_mk_eq b with e | e
      · exact absurd e.symm hb.2
      · simp only [e, cc]
  rw [Finset.sum_add_distrib, h1, h2, h3, Finset.sum_filter_add_sum_filter_not,
    Finset.sum_filter_add_sum_filter_not]
end Ba
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld Qb Zb)
open WeilDeligneTheory (ptV)

namespace Ba
theorem le_of_inc {F K : Fld} [Algebra F K] (hi : Inc F K) : F ≤ K := fun x hx => by
  have e := hi ⟨x, hx⟩
  have m := (algebraMap F K ⟨x, hx⟩).2
  rwa [e] at m
theorem alg_eq {F K : Fld} [Algebra F K] (hi : Inc F K) (h : F ≤ K) : algebraMap F K = incl h :=
  RingHom.ext fun x => Subtype.ext (hi x)
end Ba
theorem parS : IsobaricParameterSatakeMatch := fun U k _ S => by
  refine ⟨fun v hv => ?_, fun τ h => ?_, fun τ h => ?_⟩
  · have hu : ∀ p ∈ S, SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters p.1).fin v) := fun p hp a ha =>
      hv (a.1, a.2 + p.2) (Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map.2 ⟨a, ha, rfl⟩⟩)
    refine ⟨fun p hp => (U k p.1 v).1.2 (hu p hp), ?_⟩
    show SymmetricPowerDeduction.Loc.sat (S.bind _) = _
    rw [Ba.sat_bind]
    refine Multiset.bind_congr fun p hp => ?_
    rw [Ba.sat_shift _ (ClassFieldsTheory.H.q_pos (ptV k v)), (U k p.1 v).2 ((U k p.1 v).1.2 (hu p hp))]
    have e : (WeilDeligneTheory.locOf (ptV k v)).q = q v := Ba.q_eq k v
    rw [e]
  · show _ = pz (restrictRealParameterToComplex (S.bind _))
    rw [Ba.restrictRealComplex_bind, Ba.firstExponents_bind]
    refine Multiset.bind_congr fun p hp => ?_
    rw [Ba.restrictRealComplex_shift, Ba.firstExponents_shift, Ba.inf_re p.1 τ h]
    rfl
  · rw [show (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co ⟨_, h⟩ = S.bind _ from rfl]
    split_ifs with he
    · rw [Ba.firstExponents_bind]
      refine Multiset.bind_congr fun p hp => ?_
      rw [Ba.firstExponents_shift, Ba.inf_co p.1 τ h, if_pos he]
      rfl
    · rw [Ba.secondExponents_bind]
      refine Multiset.bind_congr fun p hp => ?_
      rw [Ba.secondExponents_shift, Ba.inf_co p.1 τ h, if_neg he]
      rfl

theorem b1 : B1 := fun U PS I F K _ _ _ _ hi hK C π => by
  have h := Ba.le_of_inc hi
  obtain ⟨S, hS, hR⟩ : ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum F, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsInd h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) := by
    rcases hK with hK | hK
    · exact C.firstClauseTotallyReal F K h hK π
    · exact C.firstClauseCM F K h hK π
  obtain ⟨P1, P2, P3⟩ := PS U F S
  refine ⟨S, hS, fun v hv => ?_, fun τ => ?_⟩
  · obtain ⟨u1, u2⟩ := I F K h hi (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v fun w hw => ⟨(hv w hw).1, (U K π w).1.1 (hv w hw).2⟩
    have e : (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v = indFin h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v := hR.1 v
    have t := P1 v (e ▸ u1)
    rw [e, u2] at t
    convert t using 1
    refine finsum_mem_congr rfl fun w hw => ?_
    rw [(U K π w).2 (hv w hw).2]
  · have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    have hr' := InfinitePlace.isReal_mk_iff.1 hr
    rw [P2 τ hr, hR.2 ⟨_, hr⟩, Ba.restrictRealComplex_add, Ba.firstExponents_add, Ba.pz_resRC_finset_sum, Ba.pz_resRC_finset_sum, Ba.alg_eq hi h,
      Ba.sum_emb (incl h) τ hr' (inf π)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_) (Finset.sum_congr rfl fun w _ => ?_)
    · exact (Ba.inf_of π _ w (InfinitePlace.mk_embedding _)).symm
    · have hne : ¬ ComplexEmbedding.conjugate w.1.embedding = w.1.embedding := fun e =>
        (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
      rw [Ba.pz_resRC_weilInductionComplexReal, Ba.infinityType_complexPlace π _ w (InfinitePlace.mk_embedding _),
        Ba.infinityType_complexPlace π _ w ((InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding _)), if_pos rfl, if_neg hne]
      rfl
theorem b6 : B6 := fun U PS Rs F K _ _ _ _ hi hK C π => by
  have h := Ba.le_of_inc hi
  obtain ⟨S, hS, hR⟩ : ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S) := by
    rcases hK with hK | hK
    · exact C.c6_totallyReal F K h hK π
    · exact C.isobaricBaseChangeCM F K h hK π
  obtain ⟨P1, P2, P3⟩ := PS U K S
  refine ⟨S, hS, fun w hw => ?_, fun τ => ?_⟩
  · obtain ⟨o, r⟩ := Rs F K h hi w
    obtain ⟨r1, r2⟩ := r _ ((U F π _).1.1 hw)
    have e := hR.1 _ w o
    have t := P1 w (e ▸ r1)
    rw [e, r2, (U F π _).2 hw] at t
    exact t
  · have hr : (InfinitePlace.mk (τ.comp (algebraMap F K))).IsReal := IsTotallyReal.isReal _
    have hc : (InfinitePlace.mk τ).comap (incl h) = InfinitePlace.mk (τ.comp (algebraMap F K)) := by
      rw [InfinitePlace.comap_mk, Ba.alg_eq hi h]
    rw [Ba.inf_re π _ hr]
    by_cases hre : (InfinitePlace.mk τ).IsReal
    · rw [P2 τ hre, show (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re ⟨_, hre⟩ = _ from hR.2.1 ⟨_, hr⟩ ⟨_, hre⟩ hc]
      rfl
    · have hco := InfinitePlace.not_isReal_iff_isComplex.1 hre
      rw [P3 τ hco, show (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co ⟨_, hco⟩ = _ from hR.2.2 ⟨_, hr⟩ ⟨_, hco⟩ hc]
      split_ifs
      · rfl
      · exact (Ba.pz_resRC_eq_qz_resRC _).symm
end RamanujanSelberg
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
def rkS {K : Type} [Field K] [NumberField K] (S : IsobaricMultiset K) : ℕ := (S.map fun p => p.1.1.1).sum
def RkL : Prop := Up → ∀ (K : Type) [Field K] [NumberField K],
  (∀ π : UC K, (∀ τ, (inf π τ).card = π.1.1) ∧ (∀ v, sph π v → (sat π v).card = π.1.1) ∧ ∀ᶠ v in cofinite, sph π v) ∧
  ∀ S : IsobaricMultiset K, (∀ τ, (isobaricInfChar S τ).card = rkS S) ∧ ∀ v a, HasIsobaricSatake S v a → a.card = rkS S
def IsobaricSumRealization : Prop := Up → ∀ (K : Type) [Field K] [NumberField K] (S : IsobaricMultiset K), ∃ S' : RealIsobaricSum K, ∑ i, (S'.f i).n = rkS S ∧
  (IsUnitaryIsobaric S → S'.Unitary) ∧ (∀ v a, HasIsobaricSatake S v a → S'.HasIsobaricSatakeParameters v a) ∧ ∀ τ, S'.HasIsobaricInfinitesimalCharacter τ (isobaricInfChar S τ)
def Rks : Prop := Up → RkL → ∀ (F : Type) [Field F] [NumberField F],
  (∀ (π π' : UC F) (S : IsobaricMultiset F), (∀ v, sph π v → sph π' v → HasIsobaricSatake S v ((sat π v).bind fun z => (sat π' v).map (z * ·))) →
    rkS S = π.1.1 * π'.1.1) ∧
  (∀ (π : UC F) (k : ℕ) (S : IsobaricMultiset F), π.1.1 = 2 → (∀ τ s t, inf π τ = {s, t} →
    isobaricInfChar S τ = (Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t) → rkS S = k + 1) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
    (∀ (π : UC K) (S : IsobaricMultiset F), (∀ τ : F →+* ℂ, isobaricInfChar S τ = ∑ τ' : K →+* ℂ with τ'.comp (algebraMap F K) = τ, inf π τ') →
      rkS S = π.1.1 * Module.finrank F K) ∧
    ∀ (π : UC F) (S : IsobaricMultiset K), (∀ τ : K →+* ℂ, isobaricInfChar S τ = inf π (τ.comp (algebraMap F K))) → rkS S = π.1.1
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : Pl F)
variable {v}
def HasUnitaryJacquetExponents (ρ : Rp (GLv (Fin n) v)) : Prop := ∃ ϖ, Unif v ϖ ∧ ∀ i, 0 < i → i < n → ∀ (y : ρ.Y) (c : ℂ),
  y ∉ JacquetModuleKernel ρ i → ρ.π (blockScalarDiagonal i ϖ) y - c • y ∈ JacquetModuleKernel ρ i → ‖c‖ * √(q v) ^ (i * (n - i)) = 1
end
def LocalUnitarySupportTransfer : Prop := SatakeLocalComponentProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K),
  Link φ π → HasUnitarySupercuspidalSupport v φ → HasUnitaryJacquetExponents (π.loc v)
def UnitaryJacquetSupportExponentZero : Prop := ∀ (k : Fld) [NumberField k] (π : UC k) (v : Pl k), HasUnitaryJacquetExponents (π.1.2.loc v) →
  ∀ a ∈ SymmetricPowerDeduction.Loc.sup ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v), a.2 = 0
def R3u (F : Type) [Field F] [NumberField F] : Prop := ∀ π : UC F, (∃ v, HasUnitaryJacquetExponents (π.1.2.loc v)) → TpR π
def T3u : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K), R3u k → R3u K
def Dn' : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : Form K), ∃ π : UC K, π.1.1 = f.n ∧
  (∀ v, HasUnitarySupercuspidalSupport v f.φ → HasUnitaryJacquetExponents (π.1.2.loc v)) ∧ (TpR π → f.Bounds)
def AsDn' : Prop := Down → HkL → SatakeLocalComponentProperties → LinkedFormLocalComparison → JacquetContractingOperatorEigenvalueBound → LocalUnitarySupportTransfer → Dn'
end RamanujanSelberg
end
end
section
open NumberField Matrix
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.UnramifiedFrobeniusParameter
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.GaloisRepresentationBasics
lemma fin {F : Fld} [NumberField F] {N : ℕ} (ρ : Gal F →* Mat N ℂ) (v : Pl F) (V : WeilDeligneRep₂ F (ptV F v).P ℂ N) (h0 : V.N = 0)
    (hV : ∀ w (g : Gal F), (g : CharactersWithLocalConditions.G) = w.1 → V.ρ w = dualMatrixRep₅ ρ g) (P : Ideal Zb) (σ : Gal F) (hP : P.IsMaximal)
    (ho : P.under (𝓞 F) = v.asIdeal) (hI : ∀ s : Gal F, s.1 ∈ Ine P → ρ s = 1) (hσ : IsFrob F P σ.1) :
    Unr (l := locOf (ptV F v)) V.par ∧ SymmetricPowerDeduction.Loc.sat (l := locOf (ptV F v)) V.par = (ρ σ).charpoly.roots := by
  obtain ⟨hs, e⟩ := weil.mv (ptV F v) ⟨F, inferInstance, v, P, hP, ho⟩ le_rfl ho
  generalize mv _ _ = s at hs e
  obtain rfl : P = s • (ptV F v).P := e
  let t : Gal F := ⟨s, hs⟩
  have hI' : ∀ g : (ptV F v).W, (g : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup (ptV F v).k (ptV F v).P → V.ρ g = 1 := fun g hg => by
    rw [hV g ⟨g, hg.2⟩ rfl]
    have := hI (t * (⟨g, hg.2⟩ : Gal F)⁻¹ * t⁻¹) (mem_Ine_smul.2 (by
      simpa [t, mul_assoc] using inv_mem (show g.1 ∈ Ine (ptV F v).P from hg.1)))
    have h2 : ρ (⟨g, hg.2⟩ : Gal F)⁻¹ = ρ t⁻¹ * ρ (t * (⟨g, hg.2⟩ : Gal F)⁻¹ * t⁻¹) * ρ t := by
      rw [← map_mul, ← map_mul]; congr 1; group
    show (ρ _)ᵀ = 1
    rw [h2, this, mul_one, ← map_mul, inv_mul_cancel, map_one, transpose_one]
  obtain ⟨u1, u2⟩ := unr_of (x := ptV F v) V h0 hI'
  refine ⟨u1, ?_⟩
  obtain ⟨c1, c2⟩ := weil.conj (ptV F v) s σ hs
  have m := c1.1 (mem_weilGroup_of_isFrob hσ)
  have d : deg F (ptV F v).P (s⁻¹ * σ * s) = 1 := c2.symm.trans (deg_frob hσ)
  have r := rho_eq (x := ptV F v) V.ρ hI' ⟨_, inv_mem m⟩
  have := (ptV F v).max
  rw [show deg (ptV F v).k (ptV F v).P ((⟨_, inv_mem m⟩ : (ptV F v).W) : CharactersWithLocalConditions.G) = -1 from
    (deg_inv (k := F) m).trans (by rw [d]), neg_neg, zpow_one] at r
  replace r := (hV ⟨_, inv_mem m⟩ (t⁻¹ * σ * t)⁻¹ rfl).symm.trans r
  have r' : (ρ (t⁻¹ * σ * t))ᵀ = V.ρ ⟨_, (weil.phi (ptV F v)).1⟩ := by
    rw [← inv_inv (t⁻¹ * σ * t)]; exact r
  replace u2 := (congrArg charpoly r').trans u2
  rw [charpoly_transpose, map_mul, charpoly_mul_comm, ← map_mul, mul_inv_cancel_left] at u2
  rw [u2, pol, Polynomial.roots_multiset_prod_X_sub_C]
end RamanujanSelberg.UnramifiedFrobeniusParameter
namespace RamanujanSelberg
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
theorem b5 : B5 := by
  intro U F _ _ C N ρ c hi hs
  have inv : ∀ (v : InfinitePlace F) (g : Gal F), IsConjAt F v g → g⁻¹ = g := fun v g h =>
    inv_eq_of_mul_eq_one_right (Subtype.ext (WeilDeligneTheory.F.conj_sq h))
  have dl : ∀ (v : InfinitePlace F) (g : Gal F), IsConjAt F v g → ∃ a : ℂ, a * a = 1 ∧ WeilDeligneTheory.dualMatrixRep₅ ρ g = a • 1 := fun v g h => by
    obtain ⟨a, ha⟩ := hs v g h
    refine ⟨a, ?_, ?_⟩
    · have : ρ (g * g) = 1 := by rw [show g * g = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq h), map_one]
      rw [map_mul, ha] at this
      simpa using congrFun (congrFun this ⟨0, hi.1⟩) ⟨0, hi.1⟩
    · show (ρ g⁻¹)ᵀ = _
      rw [inv v g h, ha]; simp
  obtain ⟨π, h1, h2, h3⟩ := C F N (WeilDeligneTheory.dualMatrixRep₅ ρ) (c.comp continuous_inv).matrix_transpose hi.dual
    fun v g h => (dl v g h).imp fun _ h => h.2
  refine ⟨π, h1, fun v P σ hP ho hI hσ => ?_, fun τ => ?_⟩
  · obtain ⟨V, v0, v1, v2⟩ := h2 v
    obtain ⟨a, b⟩ := UnramifiedFrobeniusParameter.fin ρ v V v0 v1 P σ hP ho hI hσ
    have sp := (U F π v).1.2 (v2 ▸ a)
    exact ⟨sp, ((U F π v).2 sp).symm.trans (v2 ▸ b)⟩
  · have h := IsTotallyReal.isReal (InfinitePlace.mk τ)
    obtain ⟨g, hg⟩ := exists_conjAt F (InfinitePlace.mk τ)
    obtain ⟨a, a1, a2⟩ := dl _ ⟨g, conjAt_mem h hg⟩ hg
    obtain ⟨p, m⟩ := h3 ⟨_, h⟩ ⟨g, conjAt_mem h hg⟩ hg
    have z : ∀ (e : Bool) (N : ℕ), pz (restrictRealParameterToComplex (Multiset.replicate N (.inl (e, 0), 0))) = Multiset.replicate N 0 := fun e N => by
      induction N with
      | zero => simp [pz, restrictRealParameterToComplex]
      | succ n ih => simp only [pz, restrictRealParameterToComplex] at ih ⊢; rw [Multiset.replicate_succ, Multiset.cons_bind, Multiset.map_add, ih]; simp [Multiset.replicate_succ]
    show Cusp.inf _ τ = _
    rw [Cusp.inf, dif_pos h]
    rcases mul_self_eq_one_iff.1 a1 with rfl | rfl
    · exact (congrArg (fun φ => pz (restrictRealParameterToComplex φ)) (p (by simpa using a2))).trans (z _ _)
    · exact (congrArg (fun φ => pz (restrictRealParameterToComplex φ)) (m (by simpa using a2))).trans (z _ _)
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
noncomputable section
namespace RamanujanSelberg
namespace AdelicModelIsomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev B (K : Type) [Field K] [NumberField K] := ((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K
def psi : Ad K ≃+* B K :=
  RingEquiv.prodCongr (InfiniteAdeleRing.ringEquiv_mixedSpace K) (RingEquiv.refl (FiniteAdeles₄ K))
def re (w : RP K) : Ad K →+* ℝ := (ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)
def co (w : CP K) : Ad K →+* ℂ := (ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)
def sn : Ad K →+* FiniteAdeles₄ K := RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)
theorem continuous_evalInfinitePlace₃ (w : InfinitePlace K) : Continuous (evI w : Ad K → w.Completion) :=
  (continuous_apply (A := fun w : InfinitePlace K => w.Completion) w).comp
    (continuous_fst (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K))
theorem re_cont (w : RP K) : Continuous (re w) :=
  (isometry_extensionEmbeddingOfIsReal w.2).continuous.comp (continuous_evalInfinitePlace₃ w.1)
theorem co_cont (w : CP K) : Continuous (co w) :=
  (isometry_extensionEmbedding w.1).continuous.comp (continuous_evalInfinitePlace₃ w.1)
theorem continuous_finiteAdelePart : Continuous (sn : Ad K → FiniteAdeles₄ K) := continuous_snd (X := InfiniteAdeleRing K) (Y := FiniteAdeles₄ K)
open scoped Classical in
def bk (y : (RP K → ℝ) × (CP K → ℂ)) : InfiniteAdeleRing K := fun w =>
  if h : w.IsReal then (ringEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩)
  else (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 h)).symm (y.2 ⟨w, not_isReal_iff_isComplex.1 h⟩)
theorem continuous_toInfiniteAdele : Continuous (bk : _ → InfiniteAdeleRing K) := by
  refine continuous_pi fun w => ?_
  by_cases h : w.IsReal
  · have : (fun y => bk (K := K) y w) = fun y => (isometryEquivRealOfIsReal h).symm (y.1 ⟨w, h⟩) :=
      funext fun y => dif_pos h
    exact this ▸ (isometryEquivRealOfIsReal h).symm.continuous.comp
      ((continuous_apply (⟨w, h⟩ : RP K)).comp continuous_fst)
  · have c := not_isReal_iff_isComplex.1 h
    have : (fun y => bk (K := K) y w) = fun y => (isometryEquivComplexOfIsComplex c).symm (y.2 ⟨w, c⟩) :=
      funext fun y => dif_neg h
    exact this ▸ (isometryEquivComplexOfIsComplex c).symm.continuous.comp
      ((continuous_apply (⟨w, c⟩ : CP K)).comp continuous_snd)
theorem psi_symm (y : B K) : psi.symm y = ((bk y.1, y.2) : InfiniteAdeleRing K × FiniteAdeles₄ K) := by
  refine psi.symm_apply_eq.2 (Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl)
  · show _ = ringEquivRealOfIsReal w.2 (bk y.1 w.1)
    rw [show bk y.1 w.1 = (ringEquivRealOfIsReal w.2).symm (y.1.1 w) from dif_pos w.2, RingEquiv.apply_symm_apply]
  · have h : ¬ w.1.IsReal := not_isReal_iff_isComplex.2 w.2
    show _ = ringEquivComplexOfIsComplex w.2 (bk y.1 w.1)
    rw [show bk y.1 w.1 = (ringEquivComplexOfIsComplex w.2).symm (y.1.2 w) from dif_neg h, RingEquiv.apply_symm_apply]
theorem psi_symm_cont : Continuous (psi.symm : B K → Ad K) := by
  have : (psi.symm : B K → Ad K) = fun y => ((bk y.1, y.2) : InfiniteAdeleRing K × FiniteAdeles₄ K) := funext psi_symm
  rw [this]
  exact (continuous_toInfiniteAdele.comp continuous_fst).prodMk continuous_snd
def fwd : G K n →* GK K n :=
  ((MonoidHom.pi fun w => GeneralLinearGroup.map (re w)).prod
    (MonoidHom.pi fun w => GeneralLinearGroup.map (co w))).prod (GeneralLinearGroup.map sn)
theorem fwd_cont : Continuous (fwd : G K n → GK K n) :=
  ((continuous_pi fun w => glmap_cont (re_cont w)).prodMk
    (continuous_pi fun w => glmap_cont (co_cont w))).prodMk (glmap_cont continuous_finiteAdelePart)
def ent (h : GK K n) : SquareMatrix₇ n (B K) := Matrix.of fun i j =>
  ((fun w => (h.1.1 w).val i j, fun w => (h.1.2 w).val i j), h.2.val i j)
theorem ent_one : ent (1 : GK K n) = 1 := by
  refine Matrix.ext fun i j => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    by_cases h : i = j <;> simp [ent, Matrix.one_apply, h]
theorem ent_mul (a b : GK K n) : ent (a * b) = ent a * ent b := by
  refine Matrix.ext fun i j => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp [ent, Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
def T (h : GK K n) : SquareMatrix₇ n (Ad K) := psi.symm.mapMatrix (ent h)
theorem T_one : T (1 : GK K n) = 1 := by rw [T, ent_one, map_one]
theorem T_mul (a b : GK K n) : T (a * b) = T a * T b := by simp only [T, ent_mul, map_mul]
theorem T_cont : Continuous (T : GK K n → SquareMatrix₇ n (Ad K)) := by
  refine continuous_matrix fun i j => psi_symm_cont.comp ?_
  have a (w : RP K) : Continuous fun h : GK K n => (h.1.1 w).val i j := by
    have : Continuous fun h : GK K n => h.1.1 w := (continuous_apply w).comp continuous_fst.fst
    exact (Units.continuous_val.comp this).matrix_elem i j
  have b (w : CP K) : Continuous fun h : GK K n => (h.1.2 w).val i j := by
    have : Continuous fun h : GK K n => h.1.2 w := (continuous_apply w).comp continuous_fst.snd
    exact (Units.continuous_val.comp this).matrix_elem i j
  have c : Continuous fun h : GK K n => h.2.val i j :=
    (Units.continuous_val.comp continuous_snd).matrix_elem i j
  exact ((continuous_pi a).prodMk (continuous_pi b)).prodMk c
def bw (h : GK K n) : G K n := ⟨T h, T h⁻¹, by rw [← T_mul, mul_inv_cancel, T_one],
  by rw [← T_mul, inv_mul_cancel, T_one]⟩
theorem continuous_ofProductModel : Continuous (bw : GK K n → G K n) :=
  Units.continuous_iff.2 ⟨T_cont, T_cont.comp continuous_inv⟩
theorem ofProductModel_toProductModel (g : G K n) : bw (fwd g) = g :=
  Units.ext (Matrix.ext fun i j => psi.symm_apply_apply (g.val i j))
theorem productModel_rightInverse (h : GK K n) : fwd (bw h) = h := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun i j => ?_))
    (funext fun w => Units.ext (Matrix.ext fun i j => ?_))) (Units.ext (Matrix.ext fun i j => ?_))
  · exact congrFun (congrArg (fun y : B K => y.1.1) (psi.apply_symm_apply (ent h i j))) w
  · exact congrFun (congrArg (fun y : B K => y.1.2) (psi.apply_symm_apply (ent h i j))) w
  · exact congrArg (fun y : B K => y.2) (psi.apply_symm_apply (ent h i j))
def e : G K n ≃ₜ* GK K n where
  toFun := fwd
  invFun := bw
  left_inv := ofProductModel_toProductModel
  right_inv := productModel_rightInverse
  map_mul' := map_mul fwd
  continuous_toFun := fwd_cont
  continuous_invFun := continuous_ofProductModel
theorem isAdelicModelComparison_productModelEquiv : IsAdelicModelComparison (e : G K n ≃ₜ* GK K n) := fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl⟩
end AdelicModelIsomorphism
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace RamanujanSelberg
namespace AdelicModelIsomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AdelicSymplecticBasics (Fv)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext)
section gen
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
theorem map_emb_one (ι : A →ₙ+* B) (f : B →+* C) (h : ∀ x, f (ι x) = 0) (g : GL (Fin n) A) :
    GeneralLinearGroup.map f (emb ι g) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = (1 : Matrix _ _ C) i j
  by_cases e : i = j <;> simp [Matrix.one_apply, e, h]
theorem map_emb_self (ι : A →ₙ+* B) (f : B →+* A) (h : ∀ x, f (ι x) = x) (g : GL (Fin n) A) :
    GeneralLinearGroup.map f (emb ι g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = g.val i j
  by_cases e : i = j <;> simp [e, h]
theorem map_diag (f : A →+* C) (a : Aˣ) (c : Cˣ) (h : f a = c) :
    GeneralLinearGroup.map f (blockScalarDiagonal n a) = GeneralLinearGroup.scalar (Fin n) c := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((blockScalarDiagonal n a).val i j) = (Matrix.scalar (Fin n) (c : C)) i j
  by_cases e : i = j
  · subst e; simp [blockScalarDiagonal, h, Matrix.scalar_apply]
  · simp [blockScalarDiagonal, Matrix.scalar_apply, Matrix.diagonal_apply, e]
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {e : G K n ≃ₜ* GK K n}
theorem e_ext (he : IsAdelicModelComparison e) (g : G K n) (y : GK K n)
    (h1 : ∀ w, GeneralLinearGroup.map (re w) g = y.1.1 w)
    (h2 : ∀ w, GeneralLinearGroup.map (co w) g = y.1.2 w)
    (h3 : GeneralLinearGroup.map sn g = y.2) : e g = y :=
  Prod.ext (Prod.ext (funext fun w => ((he g).1 w).trans (h1 w))
    (funext fun w => ((he g).2.1 w).trans (h2 w))) ((he g).2.2.trans h3)
theorem re_alg (w : RP K) (x : K) : re w (algebraMap K (Ad K) x) = reE w x :=
  (congrArg (fun y => y.1 w) (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K (x := x))).symm.trans
    (mixedEmbedding.mixedEmbedding_apply_isReal K x w)
theorem co_alg (w : CP K) (x : K) : co w (algebraMap K (Ad K) x) = coE w x :=
  (congrArg (fun y => y.2 w) (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K (x := x))).symm.trans
    (mixedEmbedding.mixedEmbedding_apply_isComplex K x w)
theorem e_rat (he : IsAdelicModelComparison e) (γ : GL (Fin n) K) :
    e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ :=
  e_ext he _ _ (fun w => Units.ext (Matrix.ext fun _ _ => re_alg w _))
    (fun w => Units.ext (Matrix.ext fun _ _ => co_alg w _)) (Units.ext (Matrix.ext fun _ _ => rfl))
theorem e_fin (he : IsAdelicModelComparison e) (v : Pl K) (k : GL (Fin n) (Fv K v)) : e (finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k := by
  refine e_ext he _ _ (fun w => ?_) (fun w => ?_) (gl_ext fun u => ?_)
  · refine (map_emb_one _ _ (fun x => ?_) k).trans rfl
    exact map_zero (ringEquivRealOfIsReal w.2)
  · refine (map_emb_one _ _ (fun x => ?_) k).trans rfl
    exact map_zero (ringEquivComplexOfIsComplex w.2)
  · have c : ∀ x : G K n, cp u (GeneralLinearGroup.map sn x) =
        GeneralLinearGroup.map ((ev u).comp sn) x := fun x => Units.ext rfl
    rw [c]
    by_cases h : u = v
    · subst h
      rw [cp_jF_snd]
      exact map_emb_self _ _ (fun x => RestrictedProduct.single_eq_same (fun w : Pl K => w.adicCompletionIntegers K) _ x) k
    · rw [localComponent_finiteEmbedding_of_ne₂ h]
      exact map_emb_one _ _ (fun x => RestrictedProduct.single_eq_of_ne (fun w : Pl K => w.adicCompletionIntegers K) x h) k
theorem e_re (he : IsAdelicModelComparison e) (w : RP K) (h : GL (Fin n) ℝ) :
    e (infinitePlaceEmbedding w.1 (ringEquivRealOfIsReal w.2) h) = jR w h := by
  refine e_ext he _ _ (fun w' => ?_) (fun w' => ?_) (map_emb_one _ _ (fun x => rfl) h)
  · by_cases c : w' = w
    · subst c
      refine (map_emb_self _ _ (fun x => ?_) h).trans (show (jR w' h).1.1 w' = h from Pi.mulSingle_eq_same _ _).symm
      show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w'.1 _ w'.1) = x
      rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
    · refine (map_emb_one _ _ (fun x => ?_) h).trans (show (jR w h).1.1 w' = 1 from Pi.mulSingle_eq_of_ne c _).symm
      show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
      rw [Pi.single_eq_of_ne (fun e => c (Subtype.ext e)), map_zero]
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    have c : w'.1 ≠ w.1 := fun e => not_isReal_iff_isComplex.2 w'.2 (e ▸ w.2)
    show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
    rw [Pi.single_eq_of_ne c, map_zero]
theorem e_co (he : IsAdelicModelComparison e) (w : CP K) (h : GL (Fin n) ℂ) :
    e (infinitePlaceEmbedding w.1 (ringEquivComplexOfIsComplex w.2) h) = jC w h := by
  refine e_ext he _ _ (fun w' => ?_) (fun w' => ?_) (map_emb_one _ _ (fun x => rfl) h)
  · refine (map_emb_one _ _ (fun x => ?_) h).trans rfl
    have c : w'.1 ≠ w.1 := fun e => not_isReal_iff_isComplex.2 w.2 (e ▸ w'.2)
    show ringEquivRealOfIsReal w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
    rw [Pi.single_eq_of_ne c, map_zero]
  · by_cases c : w' = w
    · subst c
      refine (map_emb_self _ _ (fun x => ?_) h).trans (show (jC w' h).1.2 w' = h from Pi.mulSingle_eq_same _ _).symm
      show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w'.1 _ w'.1) = x
      rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]
    · refine (map_emb_one _ _ (fun x => ?_) h).trans (show (jC w h).1.2 w' = 1 from Pi.mulSingle_eq_of_ne c _).symm
      show ringEquivComplexOfIsComplex w'.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w.1 _ w'.1) = 0
      rw [Pi.single_eq_of_ne (fun e => c (Subtype.ext e)), map_zero]
def uB (z : IdeleGroup₃ K) : (B K)ˣ where
  val := ((fun w => (z.1.1 w : ℝ), fun w => (z.1.2 w : ℂ)), z.2.val)
  inv := ((fun w => ((z.1.1 w)⁻¹ : ℝˣ).val, fun w => ((z.1.2 w)⁻¹ : ℂˣ).val), z.2⁻¹.val)
  val_inv := Prod.ext (Prod.ext (funext fun w => (z.1.1 w).mul_inv) (funext fun w => (z.1.2 w).mul_inv)) z.2.mul_inv
  inv_val := Prod.ext (Prod.ext (funext fun w => (z.1.1 w).inv_mul) (funext fun w => (z.1.2 w).inv_mul)) z.2.inv_mul
theorem e_cen (he : IsAdelicModelComparison e) (z : IdeleGroup₃ K) : ∃ z', e (blockScalarDiagonal n z') = scA z := by
  refine ⟨Units.mapEquiv (psi.symm : B K ≃+* Ad K).toMulEquiv (uB z), e_ext he _ _ (fun w => ?_) (fun w => ?_) ?_⟩
  · exact map_diag _ _ _ (congrFun (congrArg (fun y : B K => y.1.1) (psi.apply_symm_apply (uB z).val)) w)
  · exact map_diag _ _ _ (congrFun (congrArg (fun y : B K => y.1.2) (psi.apply_symm_apply (uB z).val)) w)
  · exact map_diag _ _ _ (congrArg (fun y : B K => y.2) (psi.apply_symm_apply (uB z).val))
theorem e_cen' (he : IsAdelicModelComparison e) (z' : (Ad K)ˣ) : ∃ z : IdeleGroup₃ K, e (blockScalarDiagonal n z') = scA z :=
  ⟨((fun w => Units.map (re w).toMonoidHom z', fun w => Units.map (co w).toMonoidHom z'), Units.map sn.toMonoidHom z'),
    e_ext he _ _ (fun w => map_diag _ _ _ rfl) (fun w => map_diag _ _ _ rfl) (map_diag _ _ _ rfl)⟩
end AdelicModelIsomorphism
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Matrix
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ComplexConjugate
noncomputable section
namespace RamanujanSelberg
namespace AdelicModelIsomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
section nat
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H H' : Type} [Group H] [Group H'] (ε : H →* H') (j : GL (Fin n) 𝕜 →* H)
theorem lie_nat (X : Matrix (Fin n) (Fin n) 𝕜) (f : H' → ℂ) (g : H) :
    lie j X (fun x => f (ε x)) g = lie (ε.comp j) X f (ε g) := by
  simp only [lie, MonoidHom.comp_apply, map_mul]
theorem dE_comp_hom (a b : Fin n) (f : H' → ℂ) (g : H) :
    elementaryLieDerivative j a b (fun x => f (ε x)) g = elementaryLieDerivative (ε.comp j) a b f (ε g) := by
  simp only [elementaryLieDerivative, lie_nat]
theorem fold_nat (u : ℂ) (σ : Equiv.Perm (Fin n)) (φ : H' → ℂ) (L : List (Fin n)) :
    L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
        (fun x => φ (ε x)) =
      fun x => L.foldr (fun b f x => elementaryLieDerivative (ε.comp j) (σ b) b f x +
        if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ (ε x) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext x
    rw [dE_comp_hom]
theorem capelli_nat (u : ℂ) (φ : H' → ℂ) (g : H) :
    capelli j u (fun x => φ (ε x)) g = capelli (ε.comp j) u φ (ε g) := by
  simp only [capelli]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fold_nat]
theorem smooth_nat (hs : Function.Surjective ε) (φ : H' → ℂ) :
    SmoothAt j (fun x => φ (ε x)) ↔ SmoothAt (ε.comp j) φ := by
  constructor
  · intro h g'
    obtain ⟨g, rfl⟩ := hs g'
    obtain ⟨Φ, c, e⟩ := h g
    exact ⟨Φ, c, fun k => by simpa using e k⟩
  · intro h g
    obtain ⟨Φ, c, e⟩ := h (ε g)
    exact ⟨Φ, c, fun k => by simpa using e k⟩
theorem inf_nat (hs : Function.Surjective ε) (φ : H' → ℂ) (l : Multiset ℂ) :
    InfAt j (fun x => φ (ε x)) l ↔ InfAt (ε.comp j) φ l := by
  refine and_congr Iff.rfl (and_congr (smooth_nat ε j hs φ) ⟨fun h u g => ?_, fun h u g => ?_⟩)
  · obtain ⟨x, rfl⟩ := hs g
    rw [← capelli_nat, h]
  · rw [capelli_nat, h]
end nat
theorem no_real_complex {C : Type} [Ring C] (a : C ≃+* ℝ) (b : C ≃+* ℂ) : False := by
  have h : a (b.symm Complex.I) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
  nlinarith [sq_nonneg (a (b.symm Complex.I))]
theorem real_unique {C : Type} [Ring C] (a b : C ≃+* ℝ) : a = b := by
  have h : ((a.symm.trans b : ℝ ≃+* ℝ) : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
  refine RingEquiv.ext fun x => ?_
  have t : b (a.symm (a x)) = a x := DFunLike.congr_fun h (a x)
  rw [a.symm_apply_apply] at t
  exact t.symm
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem complex_unique (v : InfinitePlace K) (a b : v.Completion ≃+* ℂ) (ca : Continuous a) (cb : Continuous b)
    (h : ∀ x : K, a (algebraMap K _ x) = b (algebraMap K _ x)) : a = b :=
  RingEquiv.ext fun x => congrFun ((denseRange_coe v).equalizer ca cb
    (funext fun y => h (WithAbs.equiv v.1 y))) x
theorem emb_map {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (ι : A →ₙ+* B) (ι' : A' →ₙ+* B) (f : A →+* A')
    (hf : ∀ x, ι x = ι' (f x)) (g : GL (Fin n) A) : emb ι g = emb ι' (GeneralLinearGroup.map f g) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (1 + (g.val - 1).map ι) i j = (1 + ((GeneralLinearGroup.map f g).val - 1).map ι') i j
  by_cases e : i = j <;> simp [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, e, hf]
theorem jInf_conj (v : InfinitePlace K) (E : v.Completion ≃+* ℂ) (h : GL (Fin n) ℂ) :
    infinitePlaceEmbedding v (E.trans starRingAut) h = infinitePlaceEmbedding v E (cj n h) :=
  emb_map _ _ (starRingEnd ℂ) (fun x => rfl) h
variable {e : G K n ≃ₜ* GK K n}
theorem inf_e {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G K n) (j' : GL (Fin n) 𝕜 →* GK K n)
    (h : ∀ x, e (j x) = j' x) (φ : GK K n → ℂ) (l : Multiset ℂ) :
    InfAt j (fun g => φ (e g)) l ↔ InfAt j' φ l := by
  have c : (e.toMulEquiv.toMonoidHom).comp j = j' := MonoidHom.ext h
  rw [← c]
  exact inf_nat e.toMulEquiv.toMonoidHom j e.surjective φ l
theorem inf_cplx (τ : K →+* ℂ) (φ : GK K n → ℂ) (l : Multiset ℂ) (E : (InfinitePlace.mk τ).Completion ≃+* ℂ)
    (j' : GL (Fin n) ℂ →* GK K n) (cE : Continuous E) (hE : ∀ x : K, E (algebraMap K _ x) = τ x)
    (hj : ∀ h, e (infinitePlaceEmbedding _ E h) = j' h) : HasInfinitesimalCharacter τ (fun g => φ (e g)) l ↔ InfAt j' φ l := by
  constructor
  · intro H
    exact (inf_e _ _ hj _ _).1 (H.2 E cE hE)
  · intro H
    refine ⟨fun a => (no_real_complex a E).elim, fun b cb hb => ?_⟩
    rw [complex_unique _ b E cb cE (fun x => (hb x).trans (hE x).symm)]
    exact (inf_e _ _ hj _ _).2 H
theorem inf_iff (he : IsAdelicModelComparison e) (φ : GK K n → ℂ) (τ : K →+* ℂ) (l : Multiset ℂ) :
    HasInfinitesimalCharacter τ (fun g => φ (e g)) l ↔ HasInfCharProductModel τ φ l := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [HasInfCharProductModel, dif_pos h]
    have k := inf_e (e := e) _ _ (e_re he ⟨_, h⟩) φ l
    constructor
    · intro H
      exact k.1 (H.1 _)
    · intro H
      refine ⟨fun a => ?_, fun b _ _ => (no_real_complex (ringEquivRealOfIsReal h) b).elim⟩
      rw [real_unique a (ringEquivRealOfIsReal h)]
      exact k.2 H
  · have c := not_isReal_iff_isComplex.1 h
    have cE : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
    have eE : ∀ x : K, ringEquivComplexOfIsComplex c (algebraMap K _ x) = (InfinitePlace.mk τ).embedding x :=
      fun x => co_alg ⟨_, c⟩ x
    rw [HasInfCharProductModel, dif_neg h]
    by_cases t : τ = (InfinitePlace.mk τ).embedding
    · rw [if_pos t]
      exact inf_cplx τ φ l _ _ cE (fun x => (eE x).trans (DFunLike.congr_fun t x).symm) (e_co he ⟨_, c⟩)
    · rw [if_neg t]
      have t' : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ :=
        (mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ))).resolve_left fun q => t q.symm
      refine inf_cplx τ φ l ((ringEquivComplexOfIsComplex c).trans starRingAut) _
        (Complex.continuous_conj.comp cE) (fun x => ?_) (fun k => ?_)
      · have q := DFunLike.congr_fun t' x
        rw [ComplexEmbedding.conjugate_coe_eq, ← eE x] at q
        exact q
      · rw [jInf_conj]
        exact e_co he ⟨_, c⟩ _
end AdelicModelIsomorphism
end RamanujanSelberg
end
end
section
noncomputable section
namespace RamanujanSelberg
theorem exists_adelicModelComparison : AdelicModelComparisonExists := fun _ _ _ _ => ⟨AdelicModelIsomorphism.e, AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv⟩
theorem isoB : AdelicModelComparisonProperties := fun _ _ _ _ _ he =>
  ⟨AdelicModelIsomorphism.e_rat he, AdelicModelIsomorphism.e_fin he, AdelicModelIsomorphism.e_re he, AdelicModelIsomorphism.e_co he, AdelicModelIsomorphism.e_cen he, AdelicModelIsomorphism.e_cen' he⟩
theorem infE : AdelicModelInfCharTransfer := fun _ _ _ _ _ _ φ τ l he => AdelicModelIsomorphism.inf_iff he φ τ l
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.SquareIntegrableTranslateSpan
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def nu (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) : Measure (GK K n) := (μ.restrict D).map Subtype.val
variable {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
theorem fin_nu [μ.IsHaarMeasure] (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) : IsFiniteMeasure (nu μ D) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hD).1⟩
  unfold nu
  infer_instance
theorem eLp_nu (f : GK K n → ℂ) : eLpNorm f 2 (nu μ D) = eLpNorm (fun y => f y.1) 2 (μ.restrict D) :=
  LocalHarmonicAnalysis.NumberFieldFlath.me.eLpNorm_map_measure
theorem memLp_nu {f : GK K n → ℂ} : MemLp f 2 (nu μ D) ↔ MemLp (fun y => f y.1) 2 (μ.restrict D) :=
  LocalHarmonicAnalysis.NumberFieldFlath.me.memLp_map_measure_iff
theorem int_nu (f : GK K n → ℂ) : ∫ y, f y ∂(nu μ D) = ∫ y in D, f y.1 ∂μ := LocalHarmonicAnalysis.NumberFieldFlath.me.integral_map _
structure IsSquareIntegrableAutomorphicSpace (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (W : Submodule ℂ (GK K n → ℂ)) (s : ℂ) : Prop where
  hs : s.re = 0
  cen : Cen W s
  rin : SymplecticTransfer.IsRightInvariantSpace W
  cont : ∀ a ∈ W, Continuous a
  rat : ∀ a ∈ W, ∀ γ g, a (rationalToAdelicGL₄ K _ γ * g) = a g
  l2 : ∀ a ∈ W, MemLp a 2 (nu μ D)
variable {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ}
theorem IsSquareIntegrableAutomorphicSpace.tr (h : IsSquareIntegrableAutomorphicSpace μ D W s) {a} (ha : a ∈ W) (y : G1 K (Fin n)) (x) :
    rt x a y.1 = Complex.exp (s * tG x) * a (y * pj x).1 := by
  rw [rt, h.cen.eq ha, logNormDet_mul, tG_eq_zero_of_mem_G1, zero_add, normOneProj_mul, normOneProj_coe]
theorem IsSquareIntegrableAutomorphicSpace.norm_exp_mul_eq_one (h : IsSquareIntegrableAutomorphicSpace μ D W s) (t : ℝ) : ‖Complex.exp (s * t)‖ = 1 := by
  simp [Complex.norm_exp, h.hs]
theorem IsSquareIntegrableAutomorphicSpace.gam (h : IsSquareIntegrableAutomorphicSpace μ D W s) {a} (ha : a ∈ W) : ∀ γ ∈ Γ1 K (Fin n), ∀ g : G1 K (Fin n), a (γ * g).1 = a g.1 :=
  fun γ hγ g => by
    obtain ⟨c, e⟩ := mem_Γ1.1 hγ
    show a (γ.1 * g.1) = _
    rw [← e, h.rat a ha]
theorem IsSquareIntegrableAutomorphicSpace.nrm [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (x) {a} (ha : a ∈ W) :
    eLpNorm (rt x a) 2 (nu μ D) = eLpNorm a 2 (nu μ D) := by
  have := WhittakerFunctionals.right_of_lattice μ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hD).1
  rw [eLp_nu, eLp_nu, ← SymplecticTransfer.WhittakerL2Bounds.eLpNorm_mul_right_restrict (Γ := Γ1 K (Fin n)) hD (f := fun y => a y.1) (h.gam ha) (pj x)]
  have e : (fun y : G1 K (Fin n) => rt x a y.1) = Complex.exp (s * tG x) • fun y : G1 K (Fin n) => a (y * pj x).1 :=
    funext fun y => h.tr ha y x
  have c1 : ‖Complex.exp (s * tG x)‖ₑ = 1 := by rw [← _root_.ofReal_norm, h.norm_exp_mul_eq_one, ENNReal.ofReal_one]
  refine (congrArg (fun f => eLpNorm f 2 (μ.restrict D)) e).trans ((eLpNorm_const_smul _ _ _ _).trans ?_)
  rw [c1]; exact one_mul _
def IsL2ClassMap (W : Submodule ℂ (GK K n → ℂ)) (τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)) : Prop :=
  ∀ a ∈ W, (τ a : GK K n → ℂ) =ᵐ[nu μ D] a
theorem IsSquareIntegrableAutomorphicSpace.ex_tau (h : IsSquareIntegrableAutomorphicSpace μ D W s) : ∃ τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D), IsL2ClassMap W τ := by
  let τ0 : W →ₗ[ℂ] Lp ℂ 2 (nu μ D) :=
    { toFun := fun ψ => (h.l2 _ ψ.2).toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul _ _ }
  obtain ⟨τ, hτ⟩ := τ0.exists_extend
  refine ⟨τ, fun a ha => ?_⟩
  rw [show τ a = τ0 ⟨a, ha⟩ from LinearMap.congr_fun hτ ⟨a, ha⟩]
  exact (h.l2 a ha).coeFn_toLp
variable {τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)}
theorem IsL2ClassMap.enorm (hτ : IsL2ClassMap W τ) {a} (ha : a ∈ W) : ‖τ a‖ₑ = eLpNorm a 2 (nu μ D) := by
  rw [Lp.enorm_def]; exact eLpNorm_congr_ae (hτ a ha)
theorem IsL2ClassMap.inner (hτ : IsL2ClassMap W τ) {a b} (ha : a ∈ W) (hb : b ∈ W) :
    inner ℂ (τ b) (τ a) = ∫ y, a y * conj (b y) ∂(nu μ D) := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [hτ a ha, hτ b hb] with y h1 h2
  rw [h1, h2]; simp [RCLike.inner_apply]
theorem IsSquareIntegrableAutomorphicSpace.nT [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) (x) {a} (ha : a ∈ W) :
    ‖τ (rt x a)‖ = ‖τ a‖ := by
  rw [← toReal_enorm, hτ.enorm (h.rin _ _ ha), h.nrm hD _ ha, ← hτ.enorm ha, toReal_enorm]
theorem IsSquareIntegrableAutomorphicSpace.iv [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) (x) {a b}
    (ha : a ∈ W) (hb : b ∈ W) : inner ℂ (τ (rt x a)) (τ (rt x b)) = inner ℂ (τ a) (τ b) := by
  simp only [inner_eq_sum_norm_sq_div_four, ← SymplecticTransfer.rightTranslateLinear_apply, ← map_smul, ← map_add, ← map_sub]
  simp only [SymplecticTransfer.rightTranslateLinear_apply]
  rw [h.nT hD hτ _ (add_mem ha hb), h.nT hD hτ _ (sub_mem ha hb), h.nT hD hτ _ (add_mem ha (W.smul_mem _ hb)),
    h.nT hD hτ _ (sub_mem ha (W.smul_mem _ hb))]
theorem IsSquareIntegrableAutomorphicSpace.pos [μ.IsHaarMeasure] (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) {a} (ha : a ∈ W)
    (a0 : a ≠ 0) : 0 < (inner ℂ (τ a) (τ a)).re := by
  have := WhittakerFunctionals.right_of_lattice μ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hD).1
  have n0 : τ a ≠ 0 := fun z => a0 (by
    have e := hτ.enorm ha
    rw [z, enorm_zero, eq_comm, eLp_nu] at e
    have f0 := SymplecticTransfer.WhittakerL2Bounds.zero_of_norm (Γ := Γ1 K (Fin n)) hD (f := fun y => a y.1) ((h.cont a ha).comp continuous_subtype_val)
      (h.gam ha) (by rw [← SymplecticTransfer.WhittakerL2Bounds.eLpNorm_two_sq₂, e]; simp; exact (memLp_nu.1 (h.l2 a ha)).aestronglyMeasurable)
    funext g
    rw [h.cen.eq ha, show a (pj g).1 = 0 from congrFun f0 _]; simp)
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (τ a)
  simp only [RCLike.re_to_complex] at this
  rw [this]; positivity
def PullbackSesquilinearForm₂ (τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)) : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => inner ℂ (τ b) (τ a))
    (fun a b c => by simp [inner_add_right]) (fun c a b => by simp [inner_smul_right])
    (fun a b c => by simp [inner_add_left]) (fun c a b => by simp [inner_smul_left])
theorem pullbackSesquilinearForm_apply (a b) : PullbackSesquilinearForm₂ τ a b = inner ℂ (τ b) (τ a) := rfl
end RamanujanSelberg.SquareIntegrableTranslateSpan
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.SquareIntegrableTranslateSpan
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ} {τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)} [μ.IsHaarMeasure]
set_option synthInstance.maxHeartbeats 400000 in
theorem sFinite_nu_of_fundamentalDomain (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) : SFinite (nu μ D) :=
  have := fin_nu hD
  inferInstance
theorem IsSquareIntegrableAutomorphicSpace.int (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) {b} (hb : b ∈ W) : Integrable b (nu μ D) :=
  have := fin_nu hD
  (h.l2 b hb).integrable one_le_two
set_option synthInstance.maxHeartbeats 400000 in
theorem IsSquareIntegrableAutomorphicSpace.cont_tau (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) {a} (ha : a ∈ W) :
    Continuous fun x => τ (rt x a) := by
  have := sFinite_nu_of_fundamentalDomain hD
  have : FirstCountableTopology (GK K n) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
  have ca := h.cont a ha
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  rw [ContinuousAt, EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, d0, d1⟩ := exists_between hε
  have e := SymplecticTransfer.WhittakerL2Bounds.riesz_scheffe (μ := nu μ D) (l := nhds (1 : GK K n)) (f := fun y => rt y a) (g := a)
    (fun y => (ca.comp (continuous_id.mul continuous_const)).measurable) (h.l2 a ha) ca.measurable
    (fun y => h.nrm hD y ha)
    (fun g => by simpa [rt, Function.comp_def] using (ca.comp (continuous_const_mul g)).tendsto 1)
    δ d0
  have T : Filter.Tendsto (fun x => x0⁻¹ * x) (nhds x0) (nhds (1 : GK K n)) := by
    simpa using (continuous_const_mul x0⁻¹).tendsto x0
  filter_upwards [T.eventually e] with x hx
  have r : rt x a = rt x0 (rt (x0⁻¹ * x) a) := by ext g; simp [rt, mul_assoc]
  have m := W.sub_mem ha (h.rin (x0⁻¹ * x) _ ha)
  have e2 : τ (rt x0 a) - τ (rt x a) = τ (rt x0 (a - rt (x0⁻¹ * x) a)) := by
    rw [r, ← map_sub]; rfl
  rw [edist_comm, edist_eq_enorm_sub, e2, hτ.enorm (h.rin _ _ m), h.nrm hD _ m]
  exact hx.trans_lt d1
theorem IsSquareIntegrableAutomorphicSpace.hasDerivAt_inner_rightTranslate_exp (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) {𝕜 : Type} [RCLike 𝕜]
    {j : GLFin n 𝕜 →* GK K n} {P V T} (cj : Continuous j) (hP : IsGK P) (hV : V ≤ W) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (X)
    {a} (ha : a ∈ W) : HasDerivAt (fun t : ℝ => inner ℂ (τ (rt (j (matrixExpGL X t)) (T f))) (τ a))
      (inner ℂ (τ (T (lieDerivativeAlong (MonoidHom.id _) X f))) (τ a)) 0 := by
  have := sFinite_nu_of_fundamentalDomain hD
  have h1 := (hP f hf).2.2.2 X
  have h2 := (hP _ h1).2.2.2 X
  have m0 := hV (hT _ hf).1
  have m1 := hV (hT _ h1).1
  have m2 := hV (hT _ h2).1
  have d := AutomorphicRepresentationsGL.CM.Der.lin (ν := nu μ D) (y := fun t => j (matrixExpGL X t)) (cj.comp (AutomorphicRepresentationsGL.Loc.continuous_expG X))
    (fun s t => by rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul]) ((hT _ hf).2.2 X) ((hT _ h1).2.2 X) (h.cont _ m1) (h.cont _ m2)
    (fun s => (h.nrm hD _ m2).le) (h.l2 _ m2).eLpNorm_ne_top h.rin m0 m1 (innerₛₗ ℂ (τ a) ∘ₗ τ) (C := ‖τ a‖₊) (fun ψ m => by
      rw [← hτ.enorm m]
      exact ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm (τ a) (τ ψ)))
  simpa only [LinearMap.comp_apply, innerₛₗ_apply_apply, RCLike.star_def, inner_conj_symm] using d.star
theorem IsSquareIntegrableAutomorphicSpace.fubini_integral_mul_inner_translate_eq_zero (h : IsSquareIntegrableAutomorphicSpace μ D W s) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (hτ : IsL2ClassMap W τ) {f} (hf : ∀ x, rt x f ∈ W)
    (cf : Continuous f) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [SFinite ν] {α : Z → ℂ} {j : Z → GK K n}
    (hα : Integrable α ν) (hj : Continuous j) (h0 : ∀ g, ∫ z, α z * f (g * j z) ∂ν = 0) {b} (hb : b ∈ W) :
    ∫ z, α z * inner ℂ (τ b) (τ (rt (j z) f)) ∂ν = 0 := by
  have := sFinite_nu_of_fundamentalDomain hD
  simp only [hτ.inner (hf _) hb]
  have ib : Integrable (fun y => conj (b y)) (nu μ D) := (h.int hD hb).mono
    (continuous_conj.comp (h.cont b hb)).aestronglyMeasurable (.of_forall fun y => by simp)
  have i1 : Integrable (fun p : Z × GK K n => α p.1 * conj (b p.2)) (ν.prod (nu μ D)) := hα.mul_prod ib
  have i2 : Integrable (fun p : Z × GK K n => f (p.2 * j p.1) * (α p.1 * conj (b p.2))) (ν.prod (nu μ D)) :=
    i1.bdd_mul (c := C) (cf.comp (continuous_snd.mul (hj.comp continuous_fst))).aestronglyMeasurable
      (.of_forall fun p => hC _)
  have e := integral_integral_swap (f := fun z y => f (y * j z) * (α z * conj (b y))) i2
  have e1 : ∀ z, α z * ∫ y, rt (j z) f y * conj (b y) ∂(nu μ D) = ∫ y, f (y * j z) * (α z * conj (b y)) ∂(nu μ D) :=
    fun z => by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by simp only [rt]; ring)
  simp only [e1]
  rw [e]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  have e2 : ∫ z, f (y * j z) * (α z * conj (b y)) ∂ν = conj (b y) * ∫ z, α z * f (y * j z) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by ring)
  simp [e2, h0]
end RamanujanSelberg.SquareIntegrableTranslateSpan
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
namespace SquareIntegrableTranslateSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Gd (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (s : ℂ) : Submodule ℂ (GK K n → ℂ) where
  carrier := {a | (∀ (t : ℝ) g, a (scA (aI t) * g) = Complex.exp (s * t) * a g) ∧ Continuous a ∧
    (∀ γ g, a (rationalToAdelicGL₄ K _ γ * g) = a g) ∧ MemLp a 2 (nu μ D)}
  add_mem' := fun {a b} ha hb => ⟨fun t g => by simp [ha.1, hb.1, mul_add], ha.2.1.add hb.2.1,
    fun γ g => by simp [ha.2.2.1, hb.2.2.1], ha.2.2.2.add hb.2.2.2⟩
  zero_mem' := ⟨fun t g => by simp, continuous_const, fun γ g => rfl, MemLp.zero⟩
  smul_mem' := fun c a ha => ⟨fun t g => by simp [ha.1, mul_left_comm], ha.2.1.const_smul c,
    fun γ g => by simp [ha.2.2.1], ha.2.2.2.const_smul c⟩
theorem wd_of {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))} {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ}
    (hs : s.re = 0) (h : W ≤ Gd μ D s) (r : SymplecticTransfer.IsRightInvariantSpace W) : IsSquareIntegrableAutomorphicSpace μ D W s :=
  ⟨hs, fun a ha => (h ha).1, r, fun a ha => (h ha).2.1, fun a ha => (h ha).2.2.1, fun a ha => (h ha).2.2.2⟩
theorem pi_le {π : Cusp K (Fin n)} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))} {s : ℂ} (c : Cen π.1 s)
    (hc : SymplecticTransfer.CuspRep (Γ1 K _) (𝒩 K _) μ D (π.1.map res1)) : π.1 ≤ Gd μ D s := fun a ha =>
  ⟨c a ha, π.cont ha, π.rat ha, memLp_nu.2 (hc.1.1 ⟨a, ha, rfl⟩).2.2.1⟩
theorem exists_isSquareIntegrableAutomorphicSpace_translateSpanSup {φ : GK K n → ℂ} {π μ D} (c : Cb φ) (p : PairsWithCuspidal φ π μ D) : ∃ s, IsSquareIntegrableAutomorphicSpace μ D (TranslateSpanSup φ π) s := by
  obtain ⟨hμ, hD, hc, s, s0, c1, c2⟩ := p
  have := fin_nu hD
  obtain ⟨C, hC⟩ := c.bdd
  refine ⟨s, wd_of s0 (sup_le (Submodule.span_le.2 ?_) (pi_le c1 hc)) fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨fun t g => ?_, c.cont.comp (continuous_id.mul continuous_const), fun γ g => ?_, ?_⟩
    · simp only [rt]
      rw [mul_assoc, c2 φ (Submodule.mem_span_singleton_self φ)]
    · simp only [rt]
      rw [mul_assoc, c.inv]
    · exact MemLp.of_bound (c.cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable C
        (.of_forall fun g => hC _)
  · refine fun a ha => (show TranslateSpanSup φ π ≤ (TranslateSpanSup φ π).comap (SymplecticTransfer.rtL x) from sup_le (Submodule.span_le.2 ?_) fun f hf =>
      Submodule.mem_sup_right (π.rinv x f hf)) ha
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨x * y, ?_⟩)
    ext g; simp [rt, mul_assoc]
end SquareIntegrableTranslateSpan
open SquareIntegrableTranslateSpan
theorem spec2 : Spec2 := by
  intro K _ _ n φ π μ D _ c p
  obtain ⟨s, h⟩ := exists_isSquareIntegrableAutomorphicSpace_translateSpanSup c p
  obtain ⟨hμ, hD, -⟩ := p
  obtain ⟨τ, hτ⟩ := h.ex_tau
  obtain ⟨C, hC⟩ := c.bdd
  have m : ∀ x, rt x φ ∈ TranslateSpanSup φ π := fun x => Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  have l : π.1 ≤ TranslateSpanSup φ π := le_sup_right
  refine ⟨PullbackSesquilinearForm₂ τ, ⟨fun x a ha b hb => ?_, fun a ha b hb => ?_, fun b hb b0 => ?_, fun a ha b hb => ?_, ?_, ?_⟩, fun ψ hψ => ?_⟩
  · exact h.iv hD hτ x (l hb) ha
  · exact (inner_conj_symm (τ b) (τ a)).symm
  · exact h.pos hD hτ (l hb) b0
  · exact continuous_const.inner (h.cont_tau hD hτ ha)
  · intro 𝕜 _ j P T cj hP hT f hf X a ha
    exact h.hasDerivAt_inner_rightTranslate_exp hD hτ cj hP l hT hf X ha
  · intro Z _ _ _ _ ν _ α j hα hj h0 b hb
    exact h.fubini_integral_mul_inner_translate_eq_zero hD hτ m c.cont hC ν hα hj h0 (l hb)
  · have e : rt 1 φ = φ := by ext; simp [rt]
    have := hτ.inner (e ▸ m 1) (l hψ)
    rw [int_nu] at this
    exact this
end RamanujanSelberg
end
end
section
open NumberField Matrix MeasureTheory
open scoped ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CapelliAdjointVector
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section cap
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def st (L : SquareMatrix₇ n 𝕜 → V → V) (u : ℂ) (σ : Equiv.Perm (Fin n)) (b : Fin n) (f : V) : V :=
  (Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (L (single (σ b) b 1) f - Complex.I • L (single (σ b) b RCLike.I) f) +
    (if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0) • f
def cap (L : SquareMatrix₇ n 𝕜 → V → V) (u : ℂ) (f : V) : V :=
  ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr (st L u σ) f
theorem cap_eq {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (u : ℂ) (φ : H → ℂ) : cap (lie j) u φ = capelli j u φ := by
  funext g
  rw [cap, capelli, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  refine congrArg (fun F => _ * List.foldr F φ _ g) ?_
  funext b f x
  simp only [st, elementaryLieDerivative, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ite_mul, zero_mul, div_eq_inv_mul (_ - _ * _)]
theorem cap_map {L : SquareMatrix₇ n 𝕜 → V → V} {L' : SquareMatrix₇ n 𝕜 → V' → V'} (N : Submodule ℂ V) (T : V →ₗ[ℂ] V')
    (h : ∀ X, ∀ v ∈ N, L X v ∈ N ∧ T (L X v) = L' X (T v)) (u : ℂ) {v} (hv : v ∈ N) :
    cap L u v ∈ N ∧ T (cap L u v) = cap L' u (T v) := by
  have key : ∀ σ (l : List (Fin n)), l.foldr (st L u σ) v ∈ N ∧ T (l.foldr (st L u σ) v) = l.foldr (st L' u σ) (T v) := by
    intro σ l
    induction l with
    | nil => exact ⟨hv, rfl⟩
    | cons b l ih =>
      simp only [List.foldr_cons]
      refine ⟨N.add_mem (N.smul_mem _ (N.sub_mem (h _ _ ih.1).1 (N.smul_mem _ (h _ _ ih.1).1))) (N.smul_mem _ ih.1), ?_⟩
      rw [← ih.2]
      simp only [st, map_add, map_smul, map_sub, (h _ _ ih.1).2]
  exact ⟨N.sum_mem fun σ _ => N.smul_mem _ (key σ _).1, by simp only [cap, map_sum, map_smul, (key _ _).2]⟩
end cap
theorem poly {l l' : Multiset ℂ} (h : ∀ u, (l.map (u + ·)).prod = (l'.map (u + ·)).prod) : l = l' := by
  have e : ((l.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((l'.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod := Polynomial.funext fun u => by
    simpa [Polynomial.eval_multiset_prod] using h u
  have := congrArg Polynomial.roots e
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this
theorem smooth_linearMap_conj (lam : SquareMatrix₇ n 𝕜 →ₗ[ℝ] ℝ) (X : SquareMatrix₇ n 𝕜) : SmoothG fun h : GLFin n 𝕜 => (lam (h.val * X * (h⁻¹).val) : ℂ) := by
  let lam' := LinearMap.toContinuousLinearMap (lam ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
  have s : LocalHarmonicAnalysis.Lr.B.IsSmoothInEntries₂ fun h : GLFin n 𝕜 => fun a b => (h.val * X * (h⁻¹).val) a b := by
    refine ⟨fun x a b => ∑ d, (∑ c, x a c * X c d) * ((of x).det⁻¹ * (of x).adjugate d b),
      contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ContDiffOn.sum fun d _ => ContDiffOn.mul (by fun_prop)
        ((contDiff_det_matrixOf.contDiffOn.inv fun x hx => hx).mul (ContDiff.contDiffOn ?_)), fun g => ?_⟩
    · simp only [adjugate_apply]
      refine contDiff_det_of_entries fun u v => ?_
      simp only [updateRow_apply, of_apply]; split_ifs
      · exact contDiff_const
      · fun_prop
    · funext a b
      show (g.val * X * (g⁻¹).val) a b = _
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
      rfl
  exact (s.comp' lam'.contDiff).comp' Complex.ofRealCLM.contDiff
theorem exp_neg' (X : SquareMatrix₇ n 𝕜) (t : ℝ) : matrixExpGL (-X) t = (matrixExpGL X t)⁻¹ := by
  rw [← expG_neg]; exact Units.ext (by simp [expG_val])
end RamanujanSelberg.CapelliAdjointVector
end
end
