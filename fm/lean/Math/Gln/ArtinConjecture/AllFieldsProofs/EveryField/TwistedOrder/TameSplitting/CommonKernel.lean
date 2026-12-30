import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist.TameCharacterCommonKernel
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem end_linear (k : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p]) (z : ℤ_[p]) :
    (k (.ofAdd z)).toAdd = z * (k (.ofAdd 1)).toAdd := by
  have c₁ : Continuous fun z : ℤ_[p] => (k (.ofAdd z)).toAdd := continuous_toAdd.comp (k.continuous.comp continuous_ofAdd)
  exact congrFun (PadicInt.denseRange_natCast.equalizer c₁ (continuous_id.mul continuous_const) (funext fun n => by
    change (k (.ofAdd (n : ℤ_[p]))).toAdd = (n : ℤ_[p]) * _
    rw [show (Multiplicative.ofAdd (n : ℤ_[p])) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ n by simp [← ofAdd_nsmul], map_pow, toAdd_pow, nsmul_eq_mul])) z

theorem exists_coord (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] :
    ∃ (n : ℕ) (co : Fin n → (G →ₜ* Multiplicative ℤ_[p])), (∀ g, (∀ i, co i g = 1) → IsOfFinOrder g) ∧
      (∀ z : Fin n → ℤ_[p], ∃ g, ∀ i, (co i g).toAdd = z i) ∧
      ∀ l : G →ₜ* Multiplicative ℤ_[p], ∃ a : Fin n → ℤ_[p], ∀ g, (l g).toAdd = ∑ i, a i * (co i g).toAdd := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  let co (i : Fin n) : G →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun g => .ofAdd ((e g).2.toAdd i)) fun a b => by simp,
      continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp (continuous_snd.comp e.continuous)))⟩
  refine ⟨n, co, fun g h => ?_, fun z => ⟨e.symm (1, .ofAdd z), fun i => by change ((e (e.symm (1, .ofAdd z))).2.toAdd i) = z i; rw [e.apply_symm_apply]; rfl⟩, fun l => ?_⟩
  · have : (e g).2 = 1 := Multiplicative.toAdd.injective (funext fun i => congrArg Multiplicative.toAdd (h i))
    rw [← e.symm_apply_apply g, show e g = ((e g).1, 1) from Prod.ext rfl this, he]
    exact (e g).1.2
  · let b (i : Fin n) : G := e.symm (1, .ofAdd (Pi.single i 1))
    refine ⟨fun i => (l (b i)).toAdd, fun g => ?_⟩
    let k (i : Fin n) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
      ⟨MonoidHom.mk' (fun z => l (e.symm (1, .ofAdd (Pi.single i z.toAdd)))) fun a b => by
          rw [← map_mul l, ← map_mul e.symm, Prod.mk_mul_mk, one_mul, ← ofAdd_add, ← Pi.single_add, toAdd_mul],
        l.continuous.comp (e.symm.continuous.comp (continuous_const.prodMk (continuous_ofAdd.comp ((continuous_single i).comp continuous_toAdd))))⟩
    have eg : g = ((e g).1 : G) * ∏ i, e.symm (1, .ofAdd (Pi.single i ((e g).2.toAdd i))) := by
      conv_lhs => rw [← e.symm_apply_apply g, ← Prod.fst_mul_snd (e g), map_mul, he, ← ofAdd_toAdd (e g).2, ← Finset.univ_sum_single (e g).2.toAdd]
      congr 1
      rw [← map_prod e.symm]
      refine congrArg e.symm (Prod.ext ?_ ?_) <;> simp [Prod.fst_prod, Prod.snd_prod, ofAdd_sum]
    have t : l (e g).1 = 1 := (isOfFinOrder_iff_eq_one _).1 (l.toMonoidHom.isOfFinOrder (e g).1.2)
    conv_lhs => rw [eg, map_mul, t, one_mul, map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (end_linear (k i) ((e g).2.toAdd i)).trans (mul_comm _ _)

def Extends (T : F.Lev) : Prop := ∀ (v : F.Prime), Gal.Wild v → ∀ f : v.D →ₜ* Multiplicative ℤ_[p],
  ∃ l : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], (∀ (g : F.G) (hg : ↑g ∈ v.place.D), l (T.toCl g) = f ⟨g, hg, g.2⟩) ∧
    ∀ w ∈ pPlaces p, w ∉ v.place.prime F.G → ∀ g : F.G, ↑g ∈ w.D → l (T.toCl g) = 1

theorem mem_pPlaces_of_prime {v w : Place p} (hv : v ∈ pPlaces p) (m : w ∈ v.prime F.G) : w ∈ pPlaces p := by
  obtain ⟨k, -, rfl⟩ := m
  exact Place.smul_mem_pPlaces.2 hv

theorem extends_of_onto {T : F.Lev} {R : Set (Place p)} (le : pPlaces p ⊆ T.set) (hR : R ⊆ T.set)
    (o : Aux.Onto F.G ℤ_[p] (pPlaces p) R) : Extends T := fun v hv f => by
  obtain ⟨G, a, b, c⟩ := Aux.Onto.exists_char (K := F.K) o (fun _ : Unit => v.place) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ => f
  obtain ⟨l, hl⟩ := Annihilation.exists_cl (S := T) (γ := fun g => (G g).toAdd) ⟨map_mul G, G.continuous, fun w hw g hg => congrArg Multiplicative.toAdd
    (c w (fun m => hw (hR m)) (fun _ m => hw (le (mem_pPlaces_of_prime hv m))) g hg)⟩
  · have e g : l (T.toCl g) = G g := Multiplicative.toAdd.injective (congrFun hl g).symm
    exact ⟨l, fun g hg => (e g).trans (a () g hg), fun w hw n g hg => (e g).trans (b w hw (fun _ => n) g hg)⟩


theorem Extends.sat {T : F.Lev} (ext : Extends T) {c : T.LevelClassGroup} (hc : c ∈ tameKer (Gal.wildLev F).set ∅ T) :
    ∃ d ∈ Subgroup.closure {y : T.LevelClassGroup | ∃ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ T.toCl g = y}, IsOfFinOrder (c / d) := by
  classical
  simp only [tameKer, Subgroup.mem_iInf] at hc
  let ι := {v : T.primes // Gal.Wild v.1}
  choose n co tors sur dual using fun v : ι => exists_coord (p := p) v.1.1.H
  choose l here away using fun (v : ι) (i : Fin (n v)) => ext v.1.1 v.2 ((co v i).comp (toCl v.1.1.D Set.univ))
  choose h hh using fun v : ι => sur v fun i => (l v i c).toAdd
  choose x hx using fun v : ι => toCl_surjective _ _ (h v)
  let d : T.LevelClassGroup := ∏ v : ι, T.toCl ⟨x v, (x v).2.2⟩
  refine ⟨d, prod_mem fun v _ => Subgroup.subset_closure ⟨_, v.2, _, (x v).2.1, rfl⟩, ?_⟩
  obtain ⟨N, dco, dtors, -, -⟩ := exists_coord (p := p) T.LevelClassGroup
  refine dtors _ fun i => ?_
  set L := dco i with hL
  clear_value L
  rw [map_div, div_eq_one]
  choose a ha using fun v : ι => dual v ((L.comp T.art).comp (T.incl v.1.1))
  have loc (v : ι) (g : F.G) (hg : ↑g ∈ v.1.1.place.D) :
      (L (T.toCl g)).toAdd = ∑ i, a v i * (co v i (toCl v.1.1.D Set.univ ⟨g, hg, g.2⟩)).toAdd := by
    rw [← ha v, ← T.artin_loc (T.mem_primes.1 v.1.2) g hg, T.loc_place]
    exact congrArg (fun z => (L (T.art (T.incl v.1.1 z))).toAdd) (cl_of_mem _)
  let γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p] :=
    ⟨MonoidHom.mk' (fun g => .ofAdd ((L g).toAdd - ∑ v, ∑ i, a v i * (l v i g).toAdd))
      fun g g' => Multiplicative.toAdd.injective (by simp only [map_mul, toAdd_mul, toAdd_ofAdd, mul_add, Finset.sum_add_distrib]; abel),
      continuous_ofAdd.comp ((continuous_toAdd.comp L.continuous).sub (continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_toAdd.comp (l v i).continuous)))⟩
  have tame : Tame (Gal.wildLev F).set ∅ γ := ⟨fun w hw g hg => ?_, fun w hw => hw.elim⟩
  · have z := hc γ tame
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom] at z
    have z : (L c).toAdd - ∑ v, ∑ i, a v i * (l v i c).toAdd = 0 := congrArg Multiplicative.toAdd z
    refine Multiplicative.toAdd.injective ((sub_eq_zero.1 z).trans ?_)
    rw [map_prod, toAdd_prod]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [loc v _ (x v).2.1]
    exact Finset.sum_congr rfl fun i _ => by rw [← hh v i, ← hx v]
  · let v₀ : ι := ⟨⟨F.prime w, T.mem_primes.2 (T.isLevel.pPlaces_subset (F.mover_smul w ▸ Place.smul_mem_pPlaces.2 hw))⟩,
      (F.mover_smul w ▸ Place.smul_mem_pPlaces.2 hw : (F.prime w).place ∈ pPlaces p)⟩
    let g' : F.G := ⟨F.mover w, F.mover_mem w⟩ * g * ⟨F.mover w, F.mover_mem w⟩⁻¹
    have hg' : ↑g' ∈ (F.prime w).place.D := F.mover_smul w ▸ Place.conj_mem_D_smul.2 hg
    have e : T.toCl g = T.toCl g' := by simp only [g', map_mul, map_inv, mul_inv_cancel_comm]
    change Multiplicative.ofAdd _ = 1
    rw [e, ofAdd_eq_one, sub_eq_zero, loc v₀ g' hg', Finset.sum_eq_single v₀ ?_ (by simp)]
    · exact Finset.sum_congr rfl fun i _ => by rw [here v₀ i g' hg']; rfl
    · refine fun v _ ne => Finset.sum_eq_zero fun i _ => ?_
      rw [away v i _ v₀.2 (fun m => ne (Subtype.ext (Subtype.ext ?_))) g' hg', toAdd_one, mul_zero]
      obtain ⟨k, hk, e⟩ := m
      rw [← F.prime_place v.1.1, ← F.prime_place v₀.1.1]
      exact (F.prime_eq_iff.2 ⟨k, hk, e⟩).symm

end ArtinAllFieldsProofs.RetractionTameTwist.TameCharacterCommonKernel
