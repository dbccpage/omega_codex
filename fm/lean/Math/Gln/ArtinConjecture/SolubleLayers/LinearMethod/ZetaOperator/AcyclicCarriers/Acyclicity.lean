import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AcyclicCarriers.Partition
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Finsupp
namespace ArtinSoluble.L.Op.AcyclicCarriers
open Z.K (cob cob_cons map_cob cob_mem)
set_option linter.unusedSectionVars false
section
variable {I M N : Type} [AddCommGroup M] [AddCommGroup N] {H : List I → AddSubgroup M} {P : List I → Prop} {z : List I →₀ M} {t : List I} {φ : M}

def bd : (List I →₀ M) →+ List I →₀ M := liftAddHom (cob singleAddHom)
theorem bd_single : bd (single t φ) = cob (single · φ) t := (liftAddHom_apply_single _ _ _).trans (map_cob (AddMonoidHom.eval φ) _ _)
theorem bd_bd (z : List I →₀ M) : bd (bd z) = 0 := by
  induction z using induction_linear <;> simp [bd_single, map_cob, *]
def mr (e : M →+ N) : (List I →₀ M) →+ List I →₀ N := mapRange.addMonoidHom e
@[simp] theorem chainMapRange_apply (e : M →+ N) : mr e z t = e (z t) := rfl
@[simp] theorem mapRange_chain_single (e : M →+ N) : mr e (single t φ) = single t (e φ) := by simp [mr]
theorem boundary_chainMapRange (e : M →+ N) (z : List I →₀ M) : bd (mr e z) = mr e (bd z) := by
  induction z using induction_linear <;> simp [bd_single, map_cob, *]
def md (f : List I → List I) : (List I →₀ M) →+ List I →₀ M := mapDomain.addMonoidHom f
@[simp] theorem mapDomain_chain_single (f) : md f (single t φ) = single (f t) φ := mapDomain_single
theorem bd_cons (i) (z : List I →₀ M) : bd (md (i :: ·) z) = z - md (i :: ·) (bd z) := by
  induction z using induction_linear <;> simp [bd_single, map_cob, cob_cons, sub_add_sub_comm, *]

variable (H P) in
def ch : AddSubgroup (List I →₀ M) where
  carrier := {z | ∀ t, z t ∈ H t ∧ (z t ≠ 0 → P t)}
  zero_mem' := by simp
  add_mem' := fun {x y} a b t => ⟨add_mem (a t).1 (b t).1, fun n => (em' (x t = 0)).elim (a t).2 fun e => (b t).2 (by simpa [e] using n)⟩
  neg_mem' := by simp
theorem single_mem (a : φ ∈ H t) (b : P t) : single t φ ∈ ch H P := fun s => by
  rcases eq_or_ne t s with rfl | n <;> simp [*]
theorem mem_of_singles (F : (List I →₀ M) →+ N) {S : AddSubgroup N} (h : ∀ t, z t ≠ 0 → F (single t (z t)) ∈ S) : F z ∈ S := by
  rw [← z.sum_single, map_finsuppSum]; exact sum_mem fun t m => h t (mem_support_iff.1 m)
theorem bd_mem (h : z ∈ ch H P) (a : ∀ t s, t ⊆ s → H s ≤ H t ∧ (P s → P t)) : bd z ∈ ch H P := mem_of_singles bd fun s n => by
  rw [bd_single]; exact cob_mem fun t k _ => single_mem ((a t s k).1 (h s).1) ((a t s k).2 ((h s).2 n))

def inX (X : Set I) : AddSubgroup (List I →₀ M) := ch (fun _ => ⊤) fun t => ∀ i ∈ t, i ∈ X
theorem boundary_mem_inX {X} (h : z ∈ inX X) : bd z ∈ inX X := bd_mem h fun _ _ s => ⟨le_rfl, fun h i m => h i (s m)⟩
theorem mapRange_mem_inX {X} (e : M →+ N) (h : z ∈ inX X) : mr e z ∈ inX X := fun t => ⟨trivial, fun n => (h t).2 fun k => n (by simp [k])⟩
end

variable {p : ℕ} [Fact p.Prime] {k V I : Type} [Field k] [NumberField k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Module ℚ V]
  {𝔠 : Cut p} {U : I → Submodule k V} {X : Set I} {𝒲 𝒲' : Finset (Submodule k V)} {P P' : Submodule k V → Prop} {W : Submodule k V} {z : List I →₀ V → ℤ}

variable (𝔠 U 𝒲 P) in
def Ch : AddSubgroup (List I →₀ V → ℤ) := ch (fun t => good 𝔠 (subs U t) ⊓ ⨅ W ∈ 𝒲, good 𝔠 {W}) fun t => P (sInf (subs U t))
variable (𝔠 U X 𝒲 P) in
def Bd : AddSubgroup (List I →₀ V → ℤ) := (Ch 𝔠 U 𝒲 P).map bd ⊔ inX X

theorem mem_all {φ : V → ℤ} : φ ∈ ⨅ W ∈ 𝒲, good 𝔠 {W} ↔ ∀ W ∈ 𝒲, Good 𝔠 {W} φ := by simp only [AddSubgroup.mem_iInf]; rfl
theorem subs_mono {t s : List I} (h : t ⊆ s) : subs U t ⊆ subs U s := Set.image_mono fun _ m => h m
theorem Ch_le_Ch_of_subset (a : 𝒲' ⊆ 𝒲) (b : ∀ W, P W → P' W) : Ch 𝔠 U 𝒲 P ≤ Ch 𝔠 U 𝒲' P' := fun _ h t =>
  ⟨⟨(h t).1.1, mem_all.2 fun W m => mem_all.1 (h t).1.2 W (a m)⟩, fun n => b _ ((h t).2 n)⟩
theorem Bd_mono (a : 𝒲' ⊆ 𝒲) (b : ∀ W, P W → P' W) : Bd 𝔠 U X 𝒲 P ≤ Bd 𝔠 U X 𝒲' P' := sup_le_sup_right (AddSubgroup.map_mono (Ch_le_Ch_of_subset a b)) _
theorem boundary_mem_goodChains (h : z ∈ Ch 𝔠 U 𝒲 P) (m : Monotone P) : bd z ∈ Ch 𝔠 U 𝒲 P :=
  bd_mem h fun _ _ s => ⟨fun _ h => ⟨Good.mono h.1 le_rfl (subs_mono s), h.2⟩, m (sInf_le_sInf (subs_mono s))⟩

variable (all : ∀ χ : V →ₗ[k] k, χ ≠ 0 → ∃ i ∈ X, U i = LinearMap.ker χ)
include all

theorem cone (hW : W ∈ 𝒲) (h : z ∈ Ch 𝔠 U 𝒲 (W ≤ ·)) (c : bd z ∈ inX X) : z ∈ away 𝔠.c (Bd 𝔠 U X 𝒲 (W ≤ ·)) := by
  obtain ⟨n, e, m, eq⟩ := partition (𝔠 := 𝔠) (W := W) (ι := z.support × Option 𝒲) (𝒰 := fun j => j.2.elim (subs U j.1) fun W => {W.1}) (φ := fun j => z j.1)
    (by rintro ⟨t, _ | W⟩; exacts [t.1.finite_toSet.image _, Set.finite_singleton _]) (by rintro ⟨t, _ | W⟩; exacts [(h t).1.1, mem_all.1 (h t).1.2 W W.2])
    fun j => mem_all.1 (h j.1).1.2 W hW
  refine ⟨n, ?_⟩
  rw [← show mr e.toAddMonoidHom z = 𝔠.c ^ n • z from Finsupp.ext fun t => (em (z t = 0)).elim (fun e => by simp [e]) fun n => eq (⟨t, mem_support_iff.2 n⟩, none)]
  refine (AddSubgroup.closure_le ((Bd 𝔠 U X 𝒲 (W ≤ ·)).comap (.mk' (fun e : Module.End ℤ (V → ℤ) => mr e.toAddMonoidHom z) fun _ _ => Finsupp.ext fun _ => rfl))).2 ?_ m
  rintro e ⟨χ, n0, le, g⟩
  obtain ⟨i, hi, eU⟩ := all χ n0
  refine AddSubgroup.mem_comap.2 (AddSubgroup.mem_sup.2 ⟨_, ⟨md (i :: ·) (mr e.toAddMonoidHom z), ?_, rfl⟩, _, ?_, add_eq_of_eq_sub (bd_cons i _)⟩)
  · refine mem_of_singles ((md (i :: ·)).comp (mr e.toAddMonoidHom)) (S := Ch 𝔠 U 𝒲 (W ≤ ·)) fun t n => ?_
    have g := fun o => g (⟨t, mem_support_iff.2 n⟩, o)
    have e : subs U (i :: t) = insert χ.ker (subs U t) := by ext; simp [subs, eU, eq_comm]
    rw [AddMonoidHom.comp_apply, mapRange_chain_single, mapDomain_chain_single]
    refine single_mem ?_ ?_ <;> rw [e]
    · exact ⟨(g none).2 ((h t).2 n), mem_all.2 fun W m => (g (.some ⟨W, m⟩)).1⟩
    · rw [sInf_insert]; exact le_inf le ((h t).2 n)
  · rw [boundary_chainMapRange]
    exact mem_of_singles _ fun t n => by rw [mapDomain_chain_single]; exact single_mem trivial (List.forall_mem_cons.2 ⟨hi, (mapRange_mem_inX _ c t).2 n⟩)

theorem acyclic (mo : Monotone P) (h : z ∈ Ch 𝔠 U 𝒲 P) (c : bd z ∈ inX X) : z ∈ away 𝔠.c (Bd 𝔠 U X 𝒲 P) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ W, P W → Module.finrank k V < Module.finrank k W + n := ⟨Module.finrank k V + 1, fun _ _ => by omega⟩
  induction n generalizing P 𝒲 z with
  | zero => exact le_away (AddSubgroup.mem_sup_right fun t => ⟨trivial, fun n => ((hn _ ((h t).2 n)).not_ge (Submodule.finrank_le _)).elim⟩)
  | succ n ih =>
  let P' := fun Y => ∃ W, P W ∧ W < Y
  have dim : ∀ Y, P' Y → Module.finrank k V < Module.finrank k Y + n := fun Y ⟨W, a, b⟩ => by have := hn W a; have := Submodule.finrank_lt_finrank_of_lt b; omega
  let part := fun W => z.filter fun t => sInf (subs U t) = W ∧ ¬ ∀ i ∈ t, i ∈ X
  have key : ∀ W, P W → ¬ P' W → part W ∈ away 𝔠.c (Bd 𝔠 U X 𝒲 P ⊔ Ch 𝔠 U 𝒲 P') := fun W pW min => by
    have a : part W ∈ Ch 𝔠 U (insert W 𝒲) (W ≤ ·) := fun t => by
      rw [filter_apply]; split_ifs with e
      · obtain ⟨rfl, e⟩ := e
        obtain ⟨i, m, -⟩ := not_forall₂.1 e
        have g : Good _ _ _ := (h t).1.1
        refine ⟨⟨g, mem_all.2 ((Finset.forall_mem_insert _ _ _).2 ⟨⟨g.1, g.2, ?_, fun 𝒯 s => ?_⟩, mem_all.1 (h t).1.2⟩)⟩, fun _ => le_rfl⟩
        · rintro _ rfl; exact (g.miss _ ⟨i, m, rfl⟩).imp fun _ k => ⟨k.1, fun u hu => k.2 u (Submodule.mem_sInf.1 hu _ ⟨i, m, rfl⟩)⟩
        · rcases Set.subset_singleton_iff_eq.1 s with rfl | rfl
          exacts [g.kill _ (Set.empty_subset _), by rw [sInf_singleton]; exact g.kill _ subset_rfl]
      · exact ⟨zero_mem _, fun n => (n rfl).elim⟩
    have b := boundary_mem_goodChains a fun _ _ l k => k.trans l
    have rest : bd (z - part W) ∈ ch (fun _ => ⊤) fun t => sInf (subs U t) ≤ W → ∀ i ∈ t, i ∈ X := bd_mem
      (fun t => ⟨trivial, fun n le => by_contra fun x => n (by
        rw [Finsupp.sub_apply, filter_apply]; split_ifs with e
        exacts [sub_self _, (sub_zero _).trans (by_contra fun n => min ⟨_, (h t).2 n, le.lt_of_ne fun k => e ⟨k, x⟩⟩)])⟩)
      fun _ _ s => ⟨le_rfl, fun h le i m => h ((sInf_le_sInf (subs_mono s)).trans le) i (s m)⟩
    obtain ⟨u, hu, du⟩ : ∃ u ∈ Ch 𝔠 U (insert W 𝒲) (W < ·), bd (part W) - u ∈ inX X := by
      refine ⟨(bd (part W)).filter fun t => W < sInf (subs U t), fun t => ?_, fun t => ⟨trivial, fun n => ?_⟩⟩
      · rw [filter_apply]; split_ifs with e; exacts [⟨(b t).1, fun _ => e⟩, ⟨zero_mem _, fun n => (n rfl).elim⟩]
      rw [Finsupp.sub_apply, filter_apply] at n; split_ifs at n with e
      · simp at n
      rw [sub_zero] at n
      exact (em' (bd z t = 0)).elim (c t).2 fun k => (rest t).2 (by simpa [k]) (eq_of_le_of_not_lt ((b t).2 n) e).ge
    obtain ⟨r, m⟩ := ih (P := (W < ·)) (fun _ _ l k => k.trans_le l) hu (by simpa [bd_bd] using boundary_mem_inX du) fun Y l => dim Y ⟨W, pW, l⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, x, hx, e⟩ := AddSubgroup.mem_sup.1 m
    have := cone all (Finset.mem_insert_self W 𝒲) (sub_mem (nsmul_mem a (𝔠.c ^ r)) (Ch_le_Ch_of_subset subset_rfl (fun _ => le_of_lt) hy)) (by
      rw [map_sub, map_nsmul, eq_sub_of_add_eq e, ← sub_add, ← nsmul_sub]; exact add_mem (nsmul_mem du _) hx)
    refine away_div r ?_
    rw [← sub_add_cancel (_ • part W) y]
    exact add_mem (away_mono dvd_rfl (le_sup_of_le_left (Bd_mono (Finset.subset_insert _ _) fun _ l => mo l pW)) this)
      (le_away (AddSubgroup.mem_sup_right (Ch_le_Ch_of_subset (Finset.subset_insert _ _) (fun _ l => ⟨W, pW, l⟩) hy)))
  have parts : ∑ W ∈ z.support.image fun t => sInf (subs U t), part W ∈ away 𝔠.c (Bd 𝔠 U X 𝒲 P ⊔ Ch 𝔠 U 𝒲 P') := sum_mem fun W hW => by
    obtain ⟨t, m, rfl⟩ := Finset.mem_image.1 hW
    refine (em' _).elim (key _ ((h t).2 (mem_support_iff.1 m))) fun k => le_away (AddSubgroup.mem_sup_right fun s => ?_)
    rw [filter_apply]; split_ifs with e; exacts [⟨(h s).1, fun _ => (congrArg P' e.1).mpr k⟩, ⟨zero_mem _, fun n => (n rfl).elim⟩]
  have rest : z - ∑ W ∈ z.support.image fun t => sInf (subs U t), part W ∈ inX X := fun t => ⟨trivial, Not.imp_symm fun (x : ¬ ∀ i ∈ t, i ∈ X) => by
    simp only [Finsupp.sub_apply, finset_sum_apply, part, filter_apply, x, not_false_eq_true, and_true, Finset.sum_ite_eq]
    split_ifs with e; exacts [sub_self _, (sub_zero _).trans (notMem_support_iff.1 fun m => e (Finset.mem_image_of_mem _ m))]⟩
  obtain ⟨r, m⟩ := add_mem (le_away (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right rest))) parts
  rw [sub_add_cancel] at m
  obtain ⟨b, hb, y, hy, e⟩ := AddSubgroup.mem_sup.1 m
  refine away_div r (e ▸ add_mem (le_away hb) (away_mono dvd_rfl (Bd_mono subset_rfl fun _ ⟨_, a, l⟩ => mo l.le a)
    (ih (P := P') (fun _ _ l ⟨W, a, b⟩ => ⟨W, a, b.trans_le l⟩) hy ?_ dim)))
  obtain ⟨_, ⟨v, -, rfl⟩, x, hx, rfl⟩ := AddSubgroup.mem_sup.1 hb
  rw [eq_sub_of_add_eq' e, map_sub, map_add, bd_bd, zero_add, map_nsmul]
  exact sub_mem (nsmul_mem c _) (boundary_mem_inX hx)

end ArtinSoluble.L.Op.AcyclicCarriers
