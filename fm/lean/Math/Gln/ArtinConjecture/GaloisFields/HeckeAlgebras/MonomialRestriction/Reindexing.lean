import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.LocalGroup
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {n cc : ℕ}

def rho (w : RamanujanSelberg.Pl D.K) : GL (Fin (2 * B.b + 1)) (w.adicCompletion D.K) ≃* GL (Fin D.N) (w.adicCompletion D.K) :=
  Units.mapEquiv (Matrix.reindexAlgEquiv (w.adicCompletion D.K) (w.adicCompletion D.K)
    (finCongr B.hp.symm)).toMulEquiv

theorem rho_val (w : RamanujanSelberg.Pl D.K) (g : GL (Fin (2 * B.b + 1)) (w.adicCompletion D.K)) (a c : Fin D.N) :
    (rho w g).val a c = g.val (Fin.cast B.hp a) (Fin.cast B.hp c) := rfl

theorem rho_inv_val (w : RamanujanSelberg.Pl D.K) (g : GL (Fin (2 * B.b + 1)) (w.adicCompletion D.K)) (a c : Fin D.N) :
    ((rho w g)⁻¹).val a c = (g⁻¹).val (Fin.cast B.hp a) (Fin.cast B.hp c) := by
  rw [← map_inv]; rfl

theorem rho_mem_KO_iff (w : RamanujanSelberg.Pl D.K) (g : G (LocalCorrespondence.lf w) (2 * B.b + 1)) :
    rho w g ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w).v D.N ↔ g ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w).v (2 * B.b + 1) := by
  rw [mem_integralGL_iff_entries, mem_integralGL_iff_entries]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · have := h1 (Fin.cast B.hp.symm p) (Fin.cast B.hp.symm q)
      rw [rho_val] at this; simpa using this
    · have := h2 (Fin.cast B.hp.symm p) (Fin.cast B.hp.symm q)
      rw [rho_inv_val] at this; simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨fun p q => by rw [rho_val]; exact h1 _ _, fun p q => by rw [rho_inv_val]; exact h2 _ _⟩

theorem rho_mem_J1g (w : RamanujanSelberg.Pl D.K) (g : G (LocalCorrespondence.lf w) (2 * B.b + 1)) :
    rho w g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) ↔ g ∈ J1g (x := LocalCorrespondence.lf w) (n := 2 * B.b + 1) (B.b + 1) := by
  rw [mem_parahoricSubgroup, mem_parahoricSubgroup, rho_mem_KO_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
    · have := h1 (Fin.cast B.hp.symm p) (Fin.cast B.hp.symm q)
      rw [rho_val] at this; simpa using this
    · have := h2 (Fin.cast B.hp.symm p) (Fin.cast B.hp.symm q) (by simpa using hp) (by simpa using hq)
      rw [rho_val] at this; simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨fun p q => by rw [rho_val]; exact h1 _ _, fun p q hp hq => by
      rw [rho_val]; exact h2 _ _ (by simpa using hp) (by simpa using hq)⟩

def jw' (w : AuxiliaryLevelPlace D n) : G (LocalCorrespondence.lf w.1) (2 * B.b + 1) →* FiniteAdelicGL₁₁ D := (transportedLocalEmbedding D w.1).comp (rho w.1).toMonoidHom

theorem atW_reindexed_embedding (w : AuxiliaryLevelPlace D n) (a : G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) : atW D w.1 (jw' w a) = tau D w.1 (rho w.1 a) :=
  componentAt_transportedLocalEmbedding _

theorem atW_reindexed_embedding_of_ne {w : AuxiliaryLevelPlace D n} {v : RamanujanSelberg.Pl D.K} (h : v ≠ w.1) (a : G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) :
    atW D v (jw' w a) = 1 := atW_jwm_of_ne h _

theorem jw'_mem (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) (a : G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) :
    jw' w a ∈ LevelSubgroup D n cc ↔ a ∈ J1g (x := LocalCorrespondence.lf w.1) (n := 2 * B.b + 1) (B.b + 1) :=
  (jwm_mem_levelSubgroup_iff hcc w _).trans (rho_mem_J1g _ _)

theorem reindexed_embedding_mem_levelSubgroup_zero (hcc : 1 ≤ cc) (w : AuxiliaryLevelPlace D n) {a : G (LocalCorrespondence.lf w.1) (2 * B.b + 1)}
    (ha : a ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w.1).v (2 * B.b + 1)) : jw' w a ∈ LevelSubgroup D 0 cc :=
  jwm_mem_levelSubgroup_zero hcc w ((rho_mem_KO_iff _ _).2 ha)

theorem jw'_comm {w w' : AuxiliaryLevelPlace D n} (h : w ≠ w') (a : G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) (a' : G (LocalCorrespondence.lf w'.1) (2 * B.b + 1)) :
    Commute (jw' w a) (jw' w' a') :=
  commute_jwm_of_atW_eq_one _ (atW_reindexed_embedding_of_ne (w := w') (v := w.1) (fun e => h (Subtype.ext e)) a')

section prod
variable [Fintype (AuxiliaryLevelPlace D n)]

def jP : (∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) →* FiniteAdelicGL₁₁ D :=
  MonoidHom.noncommPiCoprod (fun w => jw' w) (by intro i j h a a'; exact jw'_comm h a a')

def trunc (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) (S : Finset (AuxiliaryLevelPlace D n)) :
    ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1) := fun w => if w ∈ S then h w else 1

theorem trunc_empty (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) : trunc h ∅ = 1 := by
  funext w; simp [trunc]

theorem trunc_univ (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) : trunc h Finset.univ = h := by
  funext w; simp [trunc]

theorem jP_trunc_insert_eq_mul (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) {a : AuxiliaryLevelPlace D n} {S : Finset (AuxiliaryLevelPlace D n)}
    (ha : a ∉ S) : jP (trunc h (insert a S)) = jw' a (h a) * jP (trunc h S) := by
  have e : trunc h (insert a S) = Pi.mulSingle a (h a) * trunc h S := by
    funext w
    by_cases hw : w = a
    · subst hw; simp [trunc, ha]
    · simp [trunc, hw]
  rw [e, map_mul]
  unfold jP
  congr 1
  exact MonoidHom.noncommPiCoprod_mulSingle _ _ _

theorem componentAt_productEmbedding (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1)) (v : RamanujanSelberg.Pl D.K) :
    atW D v (jP h) = if hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v then tau D v (rho v (h ⟨v, hv⟩)) else 1 := by
  suffices H : ∀ S : Finset (AuxiliaryLevelPlace D n), atW D v (jP (trunc h S)) =
      if hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v then (if (⟨v, hv⟩ : AuxiliaryLevelPlace D n) ∈ S then tau D v (rho v (h ⟨v, hv⟩)) else 1) else 1 by
    have := H Finset.univ
    rw [trunc_univ] at this
    rw [this]; split_ifs <;> simp_all
  intro S
  induction S using Finset.induction_on with
  | empty => rw [trunc_empty, map_one, map_one]; split_ifs <;> simp_all
  | insert a S ha ih =>
    rw [jP_trunc_insert_eq_mul h ha, map_mul, ih]
    by_cases e : v = a.1
    · subst e
      have hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) a.1 := a.2
      rw [atW_reindexed_embedding, dif_pos hv, dif_pos hv, if_neg (by simpa using ha), if_pos (Finset.mem_insert_self _ _), mul_one]
    · rw [atW_reindexed_embedding_of_ne e, one_mul]
      by_cases hv : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v
      · rw [dif_pos hv, dif_pos hv]
        have hm : (⟨v, hv⟩ : AuxiliaryLevelPlace D n) ∈ insert a S ↔ (⟨v, hv⟩ : AuxiliaryLevelPlace D n) ∈ S := by
          rw [Finset.mem_insert]
          exact ⟨fun h' => h'.resolve_left fun h'' => e (congrArg Subtype.val h''), Or.inr⟩
        exact if_congr hm.symm rfl rfl
      · rw [dif_neg hv, dif_neg hv]

theorem jP_mem_subgroup_of_forall_mem (K : Subgroup (FiniteAdelicGL₁₁ D)) (h : ∀ w : AuxiliaryLevelPlace D n, G (LocalCorrespondence.lf w.1) (2 * B.b + 1))
    (hK : ∀ w, jw' w (h w) ∈ K) : jP h ∈ K := by
  suffices H : ∀ S : Finset (AuxiliaryLevelPlace D n), jP (trunc h S) ∈ K by
    have := H Finset.univ; rwa [trunc_univ] at this
  intro S
  induction S using Finset.induction_on with
  | empty => rw [trunc_empty, map_one]; exact K.one_mem
  | insert a S ha ih => rw [jP_trunc_insert_eq_mul h ha]; exact K.mul_mem (hK a) ih

end prod
end ArtinGaloisProofs.HeckeMonomialRestriction
