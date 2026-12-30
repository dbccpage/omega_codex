import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.LowRankTemperedness
section
variable {F : Type} [Field F] [NumberField F]

theorem tempered_of_par_of_temperedAE (U : ∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a') {f : Form F} {a : Fam F}
    (h : Par f a) (t : f.IsTemperedAtAlmostAllPlaces) : IsTemperedFamily₂ a := by
  filter_upwards [h, t] with v hv ht
  obtain ⟨a', ha', hz⟩ := ht
  rw [U f v _ _ hv ha']
  exact hz

theorem temperedAE_of_parameter {f : Form F} {a : Fam F} (h : Par f a) (t : IsTemperedFamily₂ a) : f.IsTemperedAtAlmostAllPlaces := by
  filter_upwards [h, t] with v hv ht
  exact ⟨a v, hv, ht⟩

theorem aut_cusp (L : SatakeFamilyIdentities₂ F) (T : SolubleTowers.TensorProductWithTemperedFactor F) {d e : Fam F} (hd : IsCuspidalFamily d) (he : IsCuspidalFamily e) (te : IsTemperedFamily₂ e) :
    Aut (tensorSatake d e) := by
  obtain ⟨f, hf⟩ := hd
  obtain ⟨g, hg⟩ := he
  obtain ⟨S, -, hu, hs, -⟩ := T g f (temperedAE_of_parameter hg te)
  rw [L.comm]
  refine ⟨S, hu, ?_⟩
  filter_upwards [hf, hg] with v h1 h2
  exact hs v _ _ h2 h1

theorem aut_right (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (T : SolubleTowers.TensorProductWithTemperedFactor F) {d : Fam F} (hd : IsCuspidalFamily d) (m : List (Fam F)) :
    (∀ e ∈ m, IsCuspidalFamily e) → IsTemperedFamily₂ m.sum → Aut (tensorSatake d m.sum) := by
  induction m with
  | nil =>
    intro _ _
    rw [List.sum_nil, L.comm, L.zeroL]
    exact D.zero
  | cons e m ih =>
    intro hm t
    rw [List.sum_cons] at t ⊢
    obtain ⟨t1, t2⟩ := (L.tempered_add_iff _ _).1 t
    rw [L.addR]
    exact D.add _ _ (aut_cusp L T hd (hm e (by simp)) t1) (ih (fun x hx => hm x (by simp [hx])) t2)

theorem aut_left (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (T : SolubleTowers.TensorProductWithTemperedFactor F) (l m : List (Fam F)) (hm : ∀ e ∈ m, IsCuspidalFamily e)
    (t : IsTemperedFamily₂ m.sum) : (∀ d ∈ l, IsCuspidalFamily d) → Aut (tensorSatake l.sum m.sum) := by
  induction l with
  | nil =>
    intro _
    rw [List.sum_nil, L.zeroL]
    exact D.zero
  | cons d l ih =>
    intro hl
    rw [List.sum_cons, L.addL]
    exact D.add _ _ (aut_right L D T (hl d (by simp)) m hm t) (ih fun x hx => hl x (by simp [hx]))

theorem aut_ten_of_tempered (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (T : SolubleTowers.TensorProductWithTemperedFactor F) {a b : Fam F} (ha : Aut a) (hb : Aut b) (t : IsTemperedFamily₂ b) :
    Aut (tensorSatake a b) := by
  obtain ⟨l, hl, il⟩ := D.list a ha
  obtain ⟨m, hm, im⟩ := D.list b hb
  exact D.isoA _ _ (L.tensorIso₂ _ _ _ _ (L.symm _ _ il) (L.symm _ _ im)) (aut_left L D T l m hm (L.tempered_of_iso₃ _ _ im t) hl)

theorem rank_two (α β : Pl F → ℂ) : Rank (two α β) 2 :=
  Eventually.of_forall fun v => by simp [two]

theorem tempered_sym_of_tempered_two {α β : Pl F → ℂ} (t : IsTemperedFamily₂ (two α β)) (k : ℕ) : IsTemperedFamily₂ (sym α β k) := by
  filter_upwards [t] with v hv z hz
  have h1 : ‖α v‖ = 1 := hv _ (by simp [two])
  have h2 : ‖β v‖ = 1 := hv _ (by simp [two])
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
  simp [h1, h2]

end
end TransferCuspidality.LowRankTemperedness
namespace TransferCuspidality
open TransferCuspidality.LowRankTemperedness in
theorem tensorExtendsToSums_of_operations : All SatakeFamilyIdentities₂ → All RankTwoSatakeIdentities → All DecompositionFacts → FamilyOperations → TensorExtendsToSums := by
  intro hL _ hD hO F _ _ hT
  have L := hL F
  have D := hD F
  have U := (hO F).2.1
  obtain ⟨T, C, R⟩ := hT
  have c4 : ∀ (f : Form F) a, Par f a → f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → IsTemperedFamily₂ a := by
    intro f a h t
    refine tempered_of_par_of_temperedAE U h ?_
    rcases t with t | t
    · exact t
    · exact R f t (h.mono fun v hv => ⟨a v, hv⟩)
  have c5 : ∀ (a : Fam F) n, IsCuspidalFamily a → Rank a n → n ≤ 6 → IsTemperedFamily₂ a := by
    rintro a n ⟨f, hf⟩ hr hn
    exact c4 f a hf (Or.inr (by rw [D.rankU a _ _ (D.rankP f a hf) hr]; exact hn))
  have c1 : ∀ a b : Fam F, Aut a → IsTemperedAutomorphic b → Aut (tensorSatake a b) := fun a b ha hb => aut_ten_of_tempered L D T ha hb.1 hb.2
  refine ⟨c1, ?_, ?_, c4, c5, ?_⟩
  · intro a b ha hb
    have hd : IsTemperedAutomorphic (dual b) := ⟨D.dualA _ hb.1, L.tempered_dual _ hb.2⟩
    refine ⟨⟨c1 a b ha.1 hb, L.tempered_tensor _ _ ha.2 hb.2⟩, ?_⟩
    rw [L.homE]
    exact ⟨c1 a _ ha.1 hd, L.tempered_tensor _ _ ha.2 hd.2⟩
  · rintro d b ⟨-, r, -, hi⟩ t
    exact ((L.tempered_add_iff _ _).1 (L.tempered_of_iso₃ _ _ hi t)).1
  · intro α β k hc
    have t := c5 _ 2 hc (rank_two α β) (by norm_num)
    refine ⟨?_, tempered_sym_of_tempered_two t k⟩
    obtain ⟨f, hf⟩ := hc
    have hn : f.n = 2 := D.rankU _ _ _ (D.rankP f _ hf) (rank_two α β)
    obtain ⟨S, -, hu, hs, -⟩ := C f hn k
    refine ⟨S, hu, ?_⟩
    filter_upwards [hf] with v hv
    exact hs v _ _ hv
end TransferCuspidality
