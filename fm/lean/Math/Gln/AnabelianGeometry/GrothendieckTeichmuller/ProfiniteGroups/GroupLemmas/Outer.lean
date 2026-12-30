import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem PointPushingKernel.opn {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (U : Subgroup P) :
    OpenIn U U :=
  ⟨le_rfl, ⟨⊤, by change (⊤ : Subgroup P).Normal; infer_instance⟩, inf_le_left⟩

theorem PointPushingKernel.kr (h : ForgetSurjective) {I : Type} [Finite I] (a c) :
    c ∈ PointPushingSubgroup none a ↔ c ∈ ProfiniteFundamentalGroup a ∧ profinitePathMap (fg (Function.Embedding.some : I ↪ Option I)) c = 1 := by
  rw [← ((h (Option I) a a).2 I Function.Embedding.some).2 none (by ext o; cases o <;> simp)]
  exact Iff.rfl

theorem PointPushingKernel.out (h1 : P1.All) (h2 : FreeProfiniteGroupLemmas.All) : Out := by
  intro h hex
  refine ⟨?_, ?_, ?_⟩
  · intro I _ a c hc hcm
    rcases isEmpty_or_nonempty I with hI | ⟨⟨u⟩⟩
    · rw [(h.on I a a).1 (by simp)] at hc
      exact hc
    · exact h.as I a u _ (PointPushingKernel.opn _) c hc fun s hs => hcm s hs.1
  · intro I _ a x c hc hcm
    rcases subsingleton_or_nontrivial I with hI | hI
    · have : Nat.card I ≤ 1 := Finite.card_le_one_iff_subsingleton.2 hI
      rw [(h.on (Option I) (inc a x) (inc a x)).1 (by rw [Finite.card_option]; omega)] at hc
      exact hc
    · refine h.as _ _ none _ (PointPushingKernel.opn _) c hc fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := (PointPushingKernel.kr h.on _ _).1 hs
      obtain ⟨g, hg, rfl⟩ := (hex I a x x).surjOn ⟨mem_Pi.1 hs1, hs2⟩
      exact hcm g (mem_Pi.2 hg)
  · intro I _ i a t ht
    have hl : Lam [({none, some i} : Set (Option I))] := by
      intro A hA B hB
      rw [List.mem_singleton] at hA hB
      subst hA hB
      exact Or.inl le_rfl
    obtain ⟨o, ho⟩ := ((h.ord (Option I)).1 _ hl).1
    obtain ⟨g, hg, hgt⟩ := (h.ro _ a o).2 _ t ht (ho _ (List.mem_singleton_self _))
    have hT : Tor o _ a g := ⟨hg, hl, ho⟩
    have hmem : t ∈ g '' {A | A ∈ [({none, some i} : Set (Option I))]} :=
      ⟨_, List.mem_singleton_self _, hgt⟩
    have hdec : ∀ c ∈ dec [({none, some i} : Set (Option I))] a g, c * t = t * c :=
      fun c hc => (Subgroup.mem_centralizer_iff.1 hc.2 t hmem).symm
    obtain ⟨htP, -, hcu, -⟩ := (h.cu _ a none (some (some i)) (by simp)).1 t ht
    refine ⟨fun n hn c hc e => hdec c ((h.tw _ _ _ _ _ hT).2 n hn c hc ?_), ?_, ?_⟩
    · have : multiTwist [({none, some i} : Set (Option I))] g = t := by simp [multiTwist, hgt]
      rw [this, e, mul_inv_cancel_right]
      exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hmem)) n
    · intro c hc e hk
      have hz := (h1.zp (G (M (Option I))) (G (M (Option I))) t).2.2.2.2.2.2.2.1
      have : c ∈ cl {t} := hcu 1 one_pos c ((PointPushingKernel.kr h.on _ _).2 ⟨hc, hk⟩) (by
        rw [pow_one, e, mul_inv_cancel_right]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
      obtain ⟨m, hm⟩ : c ∈ Set.range (zp t) := by rw [hz]; exact this
      exact ⟨m, hm.symm⟩
    · intro c hc
      obtain ⟨d, hd, e⟩ := (h.tl _ _ Function.Embedding.some _ _ _ _ hT).1 c hc fun A hA => by
        rw [List.mem_singleton.1 hA, hgt, ((PointPushingKernel.kr h.on _ _).1 htP).2]
        exact Commute.one_right c
      exact ⟨d, hd.1, hdec d hd, e⟩

end PadicSections.GrothendieckTeichmullerTheory
end
