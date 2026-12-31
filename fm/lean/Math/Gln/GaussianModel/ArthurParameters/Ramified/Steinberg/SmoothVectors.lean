import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.UnitaryAction
import Gln.GaussianModel.ArthurParameters.Ramified.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Ramified (Ultra)
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓡" => localRep G v

section
variable {G} {O F : Type} [CommRing O] [Field F] [Algebra O F] [TopologicalSpace F] [IsTopologicalRing F] (L : Setting G O F) (π : G.points F →* H ≃ₗᵢ[ℂ] H) {t : Poly ι}

theorem exists_antidominant {N : Ideal (Hecke L)} (ne : 1 ∉ N) (fix : ∀ A, A * st L ∈ N ↔ A ∈ N) (h : ∀ t, Symm C t → ∃ c, theta L (t - algebraMap ℂ _ c) ∈ N) :
    ∃ χ, Dominant χ⁻¹ ∧ (∀ p, theta L p ∈ N → eval χ p = 0) ∧ ∃ r, theta L r ∉ N ∧ ∀ p, theta L ((p - algebraMap ℂ _ (eval χ p)) * r) ∈ N := by
  let a : Ideal (Poly ι) := ⟨⟨⟨{p | ∀ r, st L * theta L (r * p) ∈ N}, fun p q r => by simpa only [mul_add, map_add] using N.add_mem (p r) (q r)⟩, by simp⟩,
    fun c p h r => by simpa only [smul_eq_mul, mul_assoc] using h (r * c)⟩
  have key (i p) (m : p ∈ a) : (X (-Pi.single i 1) - algebraMap ℂ _ L.q) * coact (C.s i) p ∈ a := fun r => by
    have := (fix _).1 ((mul_assoc ..).trans ((bernstein L).functional i (r * coact (C.s i) p)) ▸ N.zero_mem)
    rw [map_mul (coact _), (bernstein L).invol, mul_add, ← mul_assoc _ _ p, ← mul_assoc _ _ p, map_add, mul_add, N.add_mem_iff_left (m _)] at this
    rwa [mul_left_comm]
  obtain ⟨χ, dom, zero⟩ := exists_dominant_point (C := C) (a := a.comap (push (-.id))) (fun m => ne ((fix 1).1 (by simpa using m 1))) L.norm_lt.le fun i p m => by
    refine Set.mem_of_eq_of_mem (s := (a : Set (Poly ι))) ?_ (a.mul_mem_left (-algebraMap ℂ _ (L.q : ℂ)⁻¹ * X (Pi.single i 1)) (key i _ m))
    rw [map_mul, show push (-.id) (coact (C.s i) p) = coact (C.s i) (push (-.id) p) from poly_induction p (by simp) (by simp +contextual) (by simp +contextual), ← mul_assoc,
      map_sub, AlgHom.commutes, push_X, LinearMap.neg_apply, LinearMap.id_apply, neg_neg]
    have := (map_mul (algebraMap ℂ (Poly ι)) _ _).symm.trans ((congrArg _ (inv_mul_cancel₀ L.q_ne)).trans (map_one _))
    exact congrArg (· * _) (by linear_combination algebraMap ℂ (Poly ι) (L.q : ℂ)⁻¹ * X_neg (Pi.single i 1) - X (Pi.single i 1) * this)
  replace zero (p) (m : theta L p ∈ N) : eval χ⁻¹ p = 0 := by
    have : push (-.id) (push (-.id) p) = p ∧ eval χ⁻¹ p = eval χ (push (-.id) p) := poly_induction p (by simp [char]) (by simp +contextual) (by simp +contextual)
    exact this.2.trans (zero _ fun r => by rw [this.1, map_mul]; exact N.mul_mem_left _ (N.mul_mem_left _ m))
  exact ⟨χ⁻¹, by rwa [inv_inv], zero, exists_socle (C := C) (a := N.comap (theta L)) zero h⟩

theorem exists_approx {S} (sm : ∀ f, ∀ ε > 0, ∃ P, IsSmoothingOperator π S L.I P ∧ ‖P f - f‖ ≤ ε) (s : Symm C t) {c} (pos : 0 ≤ c) (lt : c < size L π t) :
    ∃ φ ∈ S, ¬Tendsto φ atTop (𝓝 0) ∧ (∀ k, oper L π (st L) (φ k) = φ k) ∧ ∃ z : Poly ι → ℂ, c < ‖z t‖ ∧ ∀ t, Symm C t → Acts φ (oper L π (theta L t)) (z t) := by
  obtain ⟨f, eq⟩ : ∃ f : Hecke L → H →L[ℂ] H, ∀ A, f A = oper L π (st L * (A * st L)) := ⟨_, fun _ => rfl⟩
  have val {t} (s : Symm C t) : f (theta L t) = oper L π (theta L t * st L) := by rw [eq, ← (commute_st L s).left_comm, st_st]
  have comm (A B) : Commute (f A) (f B) := by
    obtain ⟨⟨s, p, e⟩, t, q, h⟩ := And.intro (exists_symm L A) (exists_symm L B)
    rw [eq, eq, e, h]; exact .map (by rw [commute_iff_eq, theta_st_mul L p, theta_st_mul L q, mul_comm s]) _
  have adj (A) : star (f A) ∈ Set.range f := (exists_star L π A).imp fun B e => by simp [eq, e, star_st, mul_assoc]
  rw [size, ← val s] at lt
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ => lt.not_ge (by simpa)
  obtain ⟨a, top, near⟩ := exists_peripheral_approx_eigenvalue (f (theta L t))
  have : IsStarNormal (f (theta L t)) := (adj _).elim fun _ e => ⟨e ▸ comm _ _⟩
  replace lt := sub_pos.2 (lt.trans_le (show ‖f (theta L t)‖₊ ≤ ‖a‖₊ from ENNReal.coe_le_coe.1 ((IsStarNormal.spectralRadius_eq_nnnorm _).ge.trans
    (iSup₂_le fun y m => ENNReal.coe_le_coe.2 (show ‖y‖ ≤ ‖a‖ from (mem_quasispectrum_iff.1 m).elim (by simp +contextual) (top y))))) : c < ‖a‖)
  obtain ⟨ε, hε, ε1, εa⟩ := ((eventually_lt_nhds one_pos).and (eventually_lt_nhds lt)).exists_gt
  obtain ⟨x, close⟩ := near _ (half_pos hε)
  have x0 := (norm_nonneg _).trans_lt close
  obtain ⟨P, hP, le⟩ := sm x _ x0
  have cP (A) : Commute P (oper L π A) := commute_oper L π (fun g => by
    have e : proj π L.I * P * proj π L.I = P * proj π L.I := ContinuousLinearMap.ext fun y => proj_eq_self.2 fun k m =>
      congr($((hP.comm k).eq) (proj π L.I y)).symm.trans (congrArg P (proj_mem π L.I y k m))
    have c : Commute P (proj π L.I) := e.symm.trans (by simpa [hP.star, mul_assoc, show star (proj π L.I) = proj π L.I from isSelfAdjoint_starProjection _] using congrArg star e)
    exact (c.mul_right (hP.comm g)).mul_right c) A
  have : Countable C.AffWeyl := Function.Surjective.countable (f := fun p : _ × _ => ⟨p.1, p.2⟩) fun w => ⟨(w.1, w.2), rfl⟩
  let T := insert P (f '' insert (theta L t) (Set.range (cell₃ L)))
  have sub : T ∪ star T ⊆ insert P (Set.range f) := fun B m => m.elim (Or.imp_right (Set.image_subset_range _ _ ·))
    (Or.imp (fun e => star_injective (e.trans hP.star.symm)) fun ⟨A, _, e⟩ => by simpa only [e, star_star] using adj A)
  have count : T.Countable := (((Set.countable_range _).insert _).image _).insert _
  obtain ⟨φ, z, one, acts, near⟩ := exists_near (S := T ∪ star T) (count.union (count.preimage star_injective)) (fun A p B q => by
      obtain rfl | ⟨A, rfl⟩ := sub p <;> obtain e | ⟨B, rfl⟩ := sub q
      exacts [e ▸ rfl, eq B ▸ cP _, e ▸ eq A ▸ (cP _).symm, comm A B]) (fun A m => by simpa only [Set.mem_union, Set.mem_star, star_star] using m.symm)
    .univ ![P, f (theta L t)] (Fin.forall_fin_two.2 ⟨.inl (.inl rfl), .inl (.inr ⟨_, .inl rfl, rfl⟩)⟩) ![1, a] (x := x) (ε := ε ^ 2) (by
      simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, one_smul]; grw [le, close]; nlinarith)
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at near
  have big : c < ‖z (f (theta L t))‖ := by
    linarith [lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_add_lt_of_nonneg_right near (sq_nonneg _)), norm_le_insert (z (f (theta L t))) a]
  choose y all using fun A => show ∃ y, Acts φ (f A) y from hecke_induction A (fun x => ⟨_, acts _ (.inl (.inr ⟨_, .inr ⟨_, (heckeT_eq₂ L x).symm⟩, rfl⟩))⟩)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, by simpa only [eq, add_mul, mul_add, map_add] using p.add q⟩) fun c _ ⟨_, p⟩ => ⟨_, by simpa only [eq, smul_mul_assoc, mul_smul_comm, map_smul] using p.smul c⟩
  have main := acts _ (.inl (.inr ⟨_, .inl rfl, rfl⟩))
  refine ⟨(P <| oper L π (st L) <| φ ·), hP.mem _ (fun k => ((oper L π (st L)).le_of_opNorm_le (IsStarProjection.norm_le _ ⟨(IsIdempotentElem.map (st_st L) _), star_st L π⟩) _).trans
    (by simp [one])) fun _ => oper_mem L π _ _, fun null => ?_, fun k => (DFunLike.congr_fun (cP _).eq.symm _).trans (by simp [oper_oper, -map_mul]), (y <| theta L ·),
    by simpa only [(all _).unique main one], fun r s => ?_⟩
  · refine mul_ne_zero (norm_pos_iff.1 (pos.trans_lt big)) (fun e => ?_) ((main.mul (acts P (.inl (.inl rfl)))).unique ?_ one)
    · rw [e, zero_sub, norm_neg, norm_one] at near; nlinarith
    rw [val s, map_mul, mul_assoc, ← (cP _).eq]
    simpa [Acts, Function.comp_def] using ((oper L π (theta L t)).continuous.tendsto 0).comp null
  · refine (((P * oper L π (st L)).continuous.tendsto' 0 0 (map_zero _)).comp (all (theta L r))).congr fun k => ?_
    have : P * oper L π (st L) * f (theta L r) = oper L π (theta L r) * (P * oper L π (st L)) := by
      rw [val s, mul_assoc, ← map_mul, ← eq, val s, map_mul, (cP _).left_comm]
    simpa using congr($this (φ k))

def limit (A : Hecke L) : Module.End ℂ (Ultra H) := Ultra.alg (oper L π A)

variable (χ) in
structure IsForm (ξ : Ultra H) : Prop where
  norm : ‖ξ‖ = 1
  fix : limit L π (st L) ξ = ξ
  eigen {t : Poly ι} : Symm C t → limit L π (theta L t) ξ = eval χ t • ξ

end

theorem oper_theta (π : G.points K →* H ≃ₗᵢ[ℂ] H) (ℓ : Tame v) {μ} (d : C.IsDominant μ) : oper 𝓛 π (theta 𝓛 (X (ℓ.d • μ))) = shift G ℓ π μ * oper 𝓛 π 1 := by
  ext x
  rw [mul_apply_eq_comp, shift_eq G ℓ π d (oper_mem 𝓛 π 1 x), ← oper_proj, theta_X _ fun i => by rw [dotProduct_smul]; exact nsmul_nonneg (d i) _, map_smul, oper_heckeT, oper_one, shift]
  exact congrArg (fun q : ℂ => (q ^ _ • coset π _ _) _) (pow_one _).symm

theorem char_pow (μ) (k : ℕ) : char μ (χ ^ k) = char (k • μ) χ := (map_pow ..).trans (map_nsmul (charHom χ) _ _).symm

variable {G v} in
theorem isEigen_of_acts {π : G.points K →* H ≃ₗᵢ[ℂ] H} {φ : ℕ → H} (one : ∀ k, ‖φ k‖ = 1) (h : ∀ p, Acts φ (oper 𝓛 π (theta 𝓛 p)) (eval χ p)) (ℓ : Tame v) :
    IsEigen G ℓ π (χ ^ ℓ.d) φ := ⟨one, fun μ d => acts_cancel (B := oper 𝓛 π 1)
  (by simpa only [oper_theta G v π ℓ d.isDominant, eval_X, char_pow, mul_one] using h (X (ℓ.d • μ))) (by simpa only [map_one] using h 1) one_ne_zero⟩

theorem exists_eigen (π : G.points K →* H ≃ₗᵢ[ℂ] H) {Q x} (c : ∀ g, Commute Q (coset π (𝓛).I g)) (ne : x ≠ 0) (fix : x ∈ fixed π (𝓛).I) (e : Q x = x) :
    ∃ χ φ, Acts φ Q 1 ∧ ∀ ℓ : Tame v, IsEigen G ℓ π (χ ^ ℓ.d) φ := by
  obtain ⟨z, m, eq⟩ := exists_joint (T := Option.elim' Q fun μ => oper 𝓛 π (theta 𝓛 (X μ))) (z := 1) (by
    rintro (_ | μ) (_ | ν)
    exacts [rfl, commute_oper 𝓛 π c _, (commute_oper 𝓛 π c _).symm, ((Commute.all _ _).map _).map _]) {none, some 0} fun s sub ε pos => ⟨x, ne, fun j m => by
      obtain rfl | rfl := sub m <;> simp [e, oper_one, proj_eq_self.2 fix, pos, ne]⟩
  obtain ⟨φ, one, acts⟩ := mem_joint.1 m
  have mul (μ ν : ι → ℤ) : z (some (μ + ν)) = z μ * z ν := (acts _).unique (by simpa [X_add] using (acts μ).mul (acts ν)) one
  obtain ⟨χ, h⟩ := (exists_character (C := C) (z := z ∘ some) fun μ _ ν _ => mul μ ν).resolve_left fun h => by
    simpa [eq, show z C.reg = 0 from h _ C.A_reg_pos] using mul C.reg (-C.reg)
  exact ⟨χ, φ, by simpa [eq] using acts none, isEigen_of_acts one (acts_theta 𝓛 π fun μ d => h μ d ▸ acts μ)⟩

variable {G v} in
theorem inSpec_of_occurs {ℓ : Tame v} (h : Occurs G ℓ χ) (dom : Dominant χ⁻¹) (one : ℓ.d = 1) (all : ∀ s, Valued.v s.1 = 1 → s ∈ ℓ.S) : InSpec 𝓛 𝓡 χ := by
  obtain ⟨φ, -, h⟩ := h
  refine inSpec_of_acts 𝓛 𝓡 (fun a => ?_) h.1 (acts_theta 𝓛 𝓡 fun μ d => (h.2 μ d).congr fun k => ?_) dom
  · obtain ⟨z, e⟩ := (global_spec v).2.2
    obtain ⟨U, h⟩ := exists_isometry (E := E) (G := G) (outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom z) a) (continuous_outer ..).measurable (outerAut G _ (.ofAdd a)).surjective
      (outer_mem G (algebraMap E 𝔸[E]) z a)
    refine norm_oper_le 𝓛 𝓡 U fun x f => ?_
    simp only [MonoidHom.comp_apply, ← h]
    refine congrArg (U <| automorphic G E · f) ?_
    refine eq_of_roots ((G.place v).comp (outer G (global v).τ a)) ((outer G (Units.map (algebraMap E 𝔸[E]).toMonoidHom z) a).comp (G.place v)) (fun α c => ?_) x
    simp only [MonoidHom.comp_apply, outer_root, place_root, ← e, ← map_zpow]
    exact congrArg _ (adeleAt_mul v _ c)
  have := oper_theta G v 𝓡 ℓ d.isDominant
  rw [one, one_smul, oper_one, show (𝓛).I = iwahori G ℓ from Subgroup.ext fun _ => (mem_iwahori G (full v) fun _ => id).trans (mem_iwahori G ℓ all).symm] at this
  simp only [this, shift, mul_apply_eq_comp, _root_.smul_apply, coset_apply, proj_proj]

variable {G v} in
theorem exists_form {t} (s : Symm C t) {c} (pos : 0 ≤ c) (lt : c < size 𝓛 𝓡 t) :
    ∃ χ ξ, IsForm χ 𝓛 𝓡 ξ ∧ c < ‖eval χ t‖ ∧ Dominant χ⁻¹ ∧ ∀ ℓ : Tame v, Occurs G ℓ (χ ^ ℓ.d) := by
  obtain ⟨φ, mem, ne, fix, z, lt, acts⟩ := exists_approx 𝓛 𝓡 (exists_smooths _ (G.haar E) (Maass.Adelic.AdelicHaarMeasure.invInvariant _) (automorphic G E) (G.continuous_place v)
    (G.continuous_component v) (G.component_place v) (fun _ => G.commute_place v) (𝓛).isOpen) s pos lt
  obtain ⟨ψ, one, sm, stay, keep⟩ := exists_units (automorphic G E) ne
  replace fix : ∀ k, oper 𝓛 𝓡 (st 𝓛) (ψ k) = ψ k := stay ((oper 𝓛 𝓡 (st 𝓛)).1.eqLocus .id) fix
  have inv (k) := ((st_eq_self 𝓛 𝓡).1 (fix k)).1
  obtain ⟨N, iff⟩ : ∃ N : Ideal (Hecke 𝓛), ∀ A, A ∈ N ↔ Tendsto (oper 𝓛 𝓡 A <| ψ ·) atTop (𝓝 0) := ⟨⟨⟨⟨{A | Tendsto (oper 𝓛 𝓡 A <| ψ ·) atTop (𝓝 0)},
    fun p q => by simpa using Tendsto.add p q⟩, by simp⟩, fun A _ p => by simpa [Function.comp_def] using ((oper 𝓛 𝓡 A).continuous.tendsto 0).comp p⟩, fun _ => .rfl⟩
  have key {t} (s : Symm C t) : theta 𝓛 (t - algebraMap ℂ _ (z t)) ∈ N := (iff _).2 ((keep _ _ (acts t s)).congr fun k => by
    rw [Algebra.algebraMap_eq_smul_one]; simp [oper_one, proj_eq_self.2 (inv k)])
  obtain ⟨χ, dom, zero, r, ne, soc⟩ := exists_antidominant 𝓛 (N := N) (fun m => by simpa [oper_one, proj_eq_self.2 (inv _), one] using ((iff _).1 m).norm)
    (by simp [iff, fix]) fun t s => ⟨_, key s⟩
  replace zero {t} (s : Symm C t) : eval χ t = z t := sub_eq_zero.1 (by simpa only [map_sub, AlgHom.commutes] using! zero _ (key s))
  let x : Spectrum.boundedNets ℕ _ := ⟨ψ, 1, (one · |>.le)⟩
  have exact {A a} (h : Acts ψ (oper 𝓛 𝓡 A) a) : limit 𝓛 𝓡 A (Ultra.mk x) = a • Ultra.mk x := by
    rw [limit, Ultra.alg_apply, Ultra.map_mk, ← sub_eq_zero, ← map_smul, ← map_sub, Ultra.mk_eq_zero]; exact h.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨ω, unit, sm', -, keep'⟩ := exists_units (automorphic G E) (mt (iff _).2 ne)
  refine ⟨χ, Ultra.mk x, ⟨by simpa [x, one, eq_comm] using Ultra.tendsto_norm x, (exact (a := 1) (by simp [Acts, fix])).trans (one_smul ..),
    fun s => zero s ▸ exact (keep _ _ (acts _ s))⟩, zero s ▸ lt, dom, fun ℓ => ⟨ω, sm' ?_, isEigen_of_acts unit (fun p => keep' _ _ (((iff _).1 (soc p)).congr fun k => ?_)) ℓ⟩⟩
  · change _ ∈ smooth (automorphic G E)
    refine hecke_induction (theta 𝓛 r) (fun g => ?_) (fun _ _ p q => by simpa only [map_add] using! add_mem p q) fun c _ p => by simpa only [map_smul] using! Submodule.smul_mem _ c p
    refine Set.mem_of_eq_of_mem (funext fun k => ?_) (mean_mem (L := (𝓛).I) (p := (g : _ ⧸ (𝓛).I)) (F := fun p k => 𝓡 p.out (ψ k)) (smooth (automorphic G E))
      fun _ _ => rep_smooth _ (G.place v _) (sm mem))
    rw [oper_heckeT, coset_apply, proj_eq_self.2 (inv k), proj_eq_avg (inv k), avg_apply]
    exact (map_mean (F := fun (p : _ ⧸ (𝓛).I) k => 𝓡 p.out (ψ k)) (.proj k)).symm
  · rw [Algebra.algebraMap_eq_smul_one]; simp [sub_mul]

end ArthurParameters.Change.KatoIdentity.Sign
