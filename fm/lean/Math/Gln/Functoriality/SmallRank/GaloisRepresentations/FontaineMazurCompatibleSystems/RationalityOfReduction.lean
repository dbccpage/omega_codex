import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.LangTheorem
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace DworkFamily
namespace ReductionRationality

section
variable {K : Type} [Field K] {n p : ℕ} [ExpChar K p]

lemma tr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : GL (Fin n) A) :
    (Matrix.GeneralLinearGroup.map f x).val.trace = f x.val.trace := by
  simp [Matrix.trace, map_sum]

variable (K n p) in
def FrobeniusGL₃ : GL (Fin n) K →* GL (Fin n) K := Matrix.GeneralLinearGroup.map (frobenius K p)

lemma Fz_val (x : GL (Fin n) K) (i j : Fin n) : (FrobeniusGL₃ K n p x).val i j = x.val i j ^ p := by
  simp [FrobeniusGL₃, frobenius_def]

variable {H : Subgroup G} {r : Rep n K}

lemma irr_fz [IsAlgClosed K] (hp : 0 < p) (h : Irr H r) : Irr H (fun g => FrobeniusGL₃ K n p (r g)) := by
  intro V hV
  have root : ∀ v : Fin n → K, ∃ w : Fin n → K, (fun i => w i ^ p) = v := fun v => by
    choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (v i) hp
    exact ⟨w, funext hw⟩
  let W : Submodule K (Fin n → K) :=
    { carrier := {v | (fun i => v i ^ p) ∈ V}
      add_mem' := fun {a b} ha hb => by
        have e : (fun i => (a + b) i ^ p) = (fun i => a i ^ p) + fun i => b i ^ p := by
          ext i
          simp [add_pow_expChar]
        show (fun i => (a + b) i ^ p) ∈ V
        rw [e]
        exact V.add_mem ha hb
      zero_mem' := by
        have e : (fun i => (0 : Fin n → K) i ^ p) = 0 := by
          ext i; simp [hp.ne']
        show (fun i => (0 : Fin n → K) i ^ p) ∈ V
        rw [e]
        exact V.zero_mem
      smul_mem' := fun c v hv => by
        have e : (fun i => (c • v) i ^ p) = c ^ p • fun i => v i ^ p := by
          ext i
          simp [mul_pow]
        show (fun i => (c • v) i ^ p) ∈ V
        rw [e]
        exact V.smul_mem _ hv }
  have mW : ∀ v, v ∈ W ↔ (fun i => v i ^ p) ∈ V := fun v => Iff.rfl
  have hW : ∀ g ∈ H, ∀ v ∈ W, (r g).val *ᵥ v ∈ W := fun g hg v hv => by
    rw [mW]
    have := hV g hg _ ((mW v).1 hv)
    convert this using 1
    ext i
    have e := RingHom.map_mulVec (frobenius K p) (r g).val v i
    simp only [frobenius_def] at e
    rw [e]
    rfl
  rcases h W hW with h0 | h1
  · left
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨w, rfl⟩ := root v
    have : w ∈ W := (mW w).2 hv
    rw [h0, Submodule.mem_bot] at this
    subst this
    ext i
    simp [hp.ne']
  · right
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨w, rfl⟩ := root v
    exact (mW w).1 (h1 ▸ Submodule.mem_top)

lemma kind_fz : LarsenPink.Kind (p ^ 1) (FrobeniusGL₃ K n p) := Or.inl fun g => by
  ext i j
  simp [Fz_val]

lemma lang_step [IsAlgClosed K] [CharP K p] (hp : p.Prime) (ho : ∀ c : Kˣ, IsOfFinOrder c) (W : GL (Fin n) K)
    (h : ∀ g ∈ H, FrobeniusGL₃ K n p (r g) = W * r g * W⁻¹) :
    ∃ Z : GL (Fin n) K, ∀ g ∈ H, FrobeniusGL₃ K n p (Z * r g * Z⁻¹) = Z * r g * Z⁻¹ := by
  obtain ⟨Y, hY⟩ := LarsenPink.lang n p 1 K (FrobeniusGL₃ K n p) hp one_pos ho kind_fz W⁻¹
  have hW : W = FrobeniusGL₃ K n p Y * Y⁻¹ := by
    rw [← inv_inj, hY]; group
  refine ⟨Y⁻¹, fun g hg => ?_⟩
  simp only [map_mul, map_inv, h g hg, hW]
  group

end

variable {p n : ℕ} [Fact p.Prime]

lemma res_eq_nat {x : Ol p} {y : ℚ_[p]} (e : (x : Ql p) = algebraMap ℚ_[p] (Ql p) y) :
    residue (Ol p) x ^ p = residue (Ol p) x := by
  have ny : ‖y‖ ≤ 1 := by
    rw [← PadicAlgCl.norm_extends p y, ← e]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2
  let Y : ℤ_[p] := ⟨y, ny⟩
  obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range Y
  have h1 : ‖Y - (m : ℤ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hm
  have h2 : ‖y - (m : ℚ_[p])‖ < 1 := by
    have : ((Y - (m : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = y - m := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rwa [PadicInt.norm_def, this] at h1
  have h3 : residue (Ol p) (x - m) = 0 := by
    refine LocalLiftingRing.res_iff.2 ?_
    rw [← PadicAlgCl.norm_extends p] at h2
    simpa [e] using h2
  have h4 : residue (Ol p) x = (m : kl p) := by
    rw [map_sub, sub_eq_zero] at h3
    simpa using h3
  rw [h4]
  have : ExpChar (kl p) p := ExpChar.prime Fact.out
  have := map_natCast (frobenius (kl p) p) m
  rwa [frobenius_def] at this

lemma fix_of {E : Fld} (hE : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal E)
    (j : Qb →+* Ql p) {e : Qb} (he : e ∈ E) {x : Ol p} (hx : (x : Ql p) = j e) :
    residue (Ol p) x ^ p = residue (Ol p) x := by
  obtain ⟨P, m, hp, ind⟩ := EllipticTateModule.DihedralCaseInduction.exists_P j
  have := LocalLiftingRing.B.mem_large (k := ⊥) (E := (⊥ : Cf p)) ind (fun a ha => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 ha
      rw [eq_ratCast, map_ratCast]
      exact SubfieldClass.ratCast_mem _ q)
    (x := e) fun g hg => mem_Gal.1 (hE P m hp hg.1) e he
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 this
  exact res_eq_nat (hx.trans hy.symm)

lemma red_loc {H : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) {g : G} (hg : g ∈ H) :
    ∀ᶠ x in 𝓝[(H : Set G)] g, red r x = red r g := by
  have hc := h.2 g hg
  have e : ∀ i j, ∀ᶠ x in 𝓝[(H : Set G)] g, ‖((gen r x).val - (gen r g).val) i j‖ < 1 := fun i j => by
    have c2 : ContinuousWithinAt (fun x => (gen r x).val i j) H g :=
      (continuous_id.matrix_elem i j).continuousAt.comp_continuousWithinAt hc
    have := Metric.tendsto_nhds.1 c2.tendsto 1 one_pos
    simpa [dist_eq_norm] using this
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (e i)] with x hx
  exact LocalLiftingRing.B.red_iff.2 hx

end ReductionRationality

end DworkFamily
end
end
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace DworkFamily
open ReductionRationality

theorem Z.polM : Z.MatrixPolarisationOfTraces := by
  intro p n N _ L ρb hL hh hi hp s hs hs' 
  rcases Nat.eq_zero_or_pos n with rfl | hm
  · exact ⟨1, fun g _ b _ => by ext i; exact i.elim0⟩
  have cm : PolarisedDeformation.CM (PolarisedDeformation.kp L) L := hL.1
  have nm : ∀ g ∈ Gal L, s * g * s⁻¹ ∈ Gal L := fun g hg => PolarisedDeformation.df4.nml cm hs hg
  have nm' : ∀ g ∈ Gal L, s⁻¹ * g * s ∈ Gal L := fun g hg => by
    simpa using PolarisedDeformation.df4.nml cm (inv_mem hs) hg
  obtain ⟨c, c1, c2⟩ := ex_c (p := p) (N - 2)
  have h1 : IsHom (Gal L) (fun g => sc n (c g) * ρb (s * g * s⁻¹)) := fun a ha b hb => by
    have e : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
    simp only [e, hh _ (nm a ha) _ (nm b hb), c2]
    apply Units.ext
    simp [sc, smul_smul, mul_assoc, Units.val_mul, mul_comm]
  have h2 : IsHom (Gal L) (fun g => tI (ρb g)) := fun a ha b hb => by
    simp only [hh a ha b hb, inverseTranspose_mul₈]
  have tr : ∀ g ∈ Gal L, (sc n (c g) * ρb (s * g * s⁻¹)).val.trace = (tI (ρb g)).val.trace := fun g hg => by
    obtain ⟨b, hb⟩ := exists_actsOnRootsOfUnityByPow₂ (p := p) g
    have := hp s hs hs' g hg b hb
    rw [← c1 g b hb] at this
    simp only [sc, tI, Units.val_mul, Units.val_mk, smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_transpose]
    rw [← hh.inv hg]
    simpa using this
  obtain ⟨X, hX⟩ := brauer_nesbitt hm h1 h2 (irr_conj hi nm' c) (irreducible_inverseTranspose hm hh hi) tr
  refine ⟨X⁻¹, fun g hg b hb => ?_⟩
  have e' : sc n (c g) * ρb (s * g * s⁻¹) = X⁻¹ * tI (ρb g) * X := by
    have := hX g hg
    simp only at this
    rw [this]; group
  have := congrArg Units.val e'
  simp only [sc, Units.val_mul, smul_mul_assoc, one_mul] at this
  rw [← c1 g b hb, this]
  simp [tI]

theorem Z.rhoL : Z.LangSchurRationalReduction := by
  classical
  intro p n _ L r E fL fE hr hi hE ⟨B, hB⟩
  rcases Nat.eq_zero_or_pos n with rfl | hm
  · exact ⟨1, fun g _ i => i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, hm⟩⟩
  have : ExpChar (kl p) p := ExpChar.prime Fact.out
  have hh : IsHom (Gal L) (red r) := fun a ha b hb => by
    simp only [red, hr.1 a ha b hb, map_mul]
  have tr : ∀ g ∈ Gal L, (red r g).val.trace ^ p = (red r g).val.trace := fun g hg => by
    have cf : ContinuousOn (fun g => decide ((red r g).val.trace ^ p = (red r g).val.trace)) (Gal L : Set G) :=
      fun a ha => (continuousWithinAt_const (b := decide ((red r a).val.trace ^ p = (red r a).val.trace))).congr_of_eventuallyEq
        ((red_loc hr ha).mono fun x hx => by simp only [hx]) rfl
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob PolarisedDeformation.hu.cheb fL cf (continuousOn_const (c := true)) ⟨insert p B, fun P hP o φ hφ => by
      have hp : (p : Zb) ∉ P := o p (Finset.mem_insert_self _ _) Fact.out
      obtain ⟨f, hf, j, e⟩ := (hB P hP (fun q a b => o q (Finset.mem_insert_of_mem a) b) hp).2 φ hφ
      have e2 := Matrix.trace_eq_neg_charpoly_coeff (gen r φ⁻¹).val
      rw [e, Polynomial.coeff_map, ← map_neg] at e2
      have e3 : (gen r φ⁻¹).val.trace = ((r φ⁻¹).val.trace : Ol p) := tr_map _ _
      have := fix_of hE j (neg_mem (hf _)) (e3.symm.trans e2)
      rw [decide_eq_true_iff, red, tr_map]
      exact this⟩ hg
    simpa using this
  obtain ⟨W, hW⟩ := brauer_nesbitt hm hh (fun a ha b hb => by simp only [hh a ha b hb, map_mul])
    hi (irr_fz (Fact.out : p.Prime).pos hi) fun g hg => by
      have e : (FrobeniusGL₃ (kl p) n p (red r g)).val.trace = (frobenius (kl p) p) (red r g).val.trace := tr_map _ _
      simp only [e, frobenius_def, tr g hg]
  obtain ⟨Z, hZ⟩ := lang_step (Fact.out : p.Prime) DworkFamily.M.MonodromyDecompositionGroup.fo W hW
  obtain ⟨X, rfl⟩ := PolarisedDeformation.th2.gl_lift Z
  refine ⟨X, fun g hg i j => ?_⟩
  rw [LocalLiftingRing.red_conjRep₂]
  have := congrArg (fun u : GL (Fin n) (kl p) => u.val i j) (hZ g hg)
  simp only [Fz_val] at this
  exact this

end DworkFamily

end
end
