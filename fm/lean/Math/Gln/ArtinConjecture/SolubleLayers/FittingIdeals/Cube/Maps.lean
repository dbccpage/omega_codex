import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Lifting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Identity
namespace ArtinSoluble.R.Cube

variable {G Pl : Type} [Group G]

def HasMaps (p : ℕ) (B : Subgroup G) (𝔏 : Set (Subgroup G)) (safe : Subgroup G → Prop) : Prop :=
  ∀ N ∈ 𝔏, ∀ m : ℕ, ∃ (E : Type) (_ : Fintype E) (s : E → ℤ) (f : E → G → G), (∀ e g, g⁻¹ * f e g ∈ B) ∧
    (∀ e, ∃ N' ∈ 𝔏, safe N' ∧ ∀ g, ∀ n ∈ N', (f e g)⁻¹ * f e (g * n) ∈ N) ∧
    (∀ N₁ ∈ 𝔏, safe N₁ → N ≤ N₁ → ∃ N' ∈ 𝔏, safe N' ∧ N' ≤ N₁ ∧ ∀ e g, ∀ n ∈ N', (f e g)⁻¹ * f e (g * n) ∈ N₁) ∧
    ∀ (A : Type) [CommRing A] (θ : G → A), (∀ g, ∀ n ∈ N, θ (g * n) = θ g) →
      ∀ g, (p : A) ^ m ∣ θ g - ∑ e, s e * θ (f e g)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G Pl]
  {p : ℕ} {D I : Pl → Subgroup G} {Bdd : Set Pl → Prop} {K B H N : Subgroup G} {Al Q Z : Set Pl}

def cls (p : ℕ) (D I : Pl → Subgroup G) (K B : Subgroup G) (Al Q : Set Pl) : Set (Subgroup G) :=
  {N | Adm p D I B Al Q N ∧ ∀ g ∈ K, ∀ x ∈ N, g * x * g⁻¹ ∈ N}

omit [IsTopologicalGroup G] [CompactSpace G] [MulAction G Pl] in
theorem Adm.mono (h : Adm p D I B Al Z H) (hQ : Q ⊆ Z) : Adm p D I B Al Q H :=
  ⟨h.le, h.isOpen, h.pow, h.unr, fun w hw => h.split w (hQ hw)⟩

theorem Arith.closure (X : Arith p D I Bdd B Al) (hB : ∀ g ∈ K, ∀ x ∈ B, g * x * g⁻¹ ∈ B) (sA : Stab K Al)
    (sZ : Stab K Z) (h : Adm p D I B Al Z H) : ∃ N ∈ cls p D I K B Al Z, N ≤ H := by
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G, ∀ x, x ∈ N ↔ ∀ g ∈ K, g * x * g⁻¹ ∈ H :=
    ⟨⨅ g ∈ K, H.comap (MulAut.conj g).toMonoidHom, by simp [Subgroup.mem_iInf]⟩
  have hle : N ≤ H := fun x hx => by simpa using (hN x).1 hx 1 K.one_mem
  refine ⟨N, ⟨⟨hle.trans h.le, ?_, ?_, ?_, ?_⟩, ?_⟩, hle⟩
  · have := H.quotient_finite_of_isOpen h.isOpen
    have := H.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_mono (H₁ := H.normalCore) (fun x hx => (hN x).2 fun g _ => hx g)
      (H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen h.isOpen)))
  · obtain ⟨k, hk⟩ := h.pow
    exact ⟨k, fun x hx => (hN _).2 fun g hg => by simpa using hk _ (hB g hg x hx)⟩
  · exact fun w hw x hx => (hN x).2 fun g hg =>
      h.unr (g • w) (by rwa [sA g hg]) ⟨X.conj_I g hx.1, hB g hg x hx.2⟩
  · exact fun w hw x hx => (hN x).2 fun g hg =>
      h.split (g • w) (by rwa [sZ g hg]) ⟨X.conj_D g hx.1, hB g hg x hx.2⟩
  · exact fun g hg x hx => (hN _).2 fun g' hg' => by simpa [mul_assoc] using (hN x).1 hx _ (mul_mem hg' hg)

omit [MulAction G Pl] in
theorem exists_quotient (hBK : B ≤ K) (hN : N ∈ cls p D I K B Al Q) :
    ∃ (Υ : Type) (_ : Group Υ) (_ : Finite Υ) (_ : IsPGroup p Υ) (f : G → Υ) (hf : HomOn B f),
      (∀ a, ∃ g ∈ B, f g = a) ∧ N = hf.comap ⊥ ∧
      ∀ N₁ ∈ cls p D I K B Al Q, N ≤ N₁ → ∃ U : Subgroup Υ, U.Normal ∧ N₁ = hf.comap U := by
  classical
  have nor : ∀ N ∈ cls p D I K B Al Q, (N.subgroupOf B).Normal := fun N hN => ⟨fun x hx g => hN.2 g (hBK g.2) x hx⟩
  have := nor N hN
  have := N.quotient_finite_of_isOpen hN.1.isOpen
  have := N.finiteIndex_of_finite_quotient
  obtain ⟨f, ef⟩ : ∃ f : G → B ⧸ N.subgroupOf B, ∀ g h, f g = QuotientGroup.mk' _ ⟨g, h⟩ :=
    ⟨fun g => if h : g ∈ B then QuotientGroup.mk' _ ⟨g, h⟩ else 1, fun g h => dif_pos h⟩
  have hf : HomOn B f := ⟨fun a ha b hb => by rw [ef a ha, ef b hb, ef _ (mul_mem ha hb)]; rfl, by
    filter_upwards [hN.1.isOpen.mem_nhds N.one_mem] with g h1 h2
    rw [ef g h2]; exact (QuotientGroup.eq_one_iff _).2 h1⟩
  have key : ∀ N₁ ≤ B, N ≤ N₁ → N₁ = hf.comap ((N₁.subgroupOf B).map (QuotientGroup.mk' _)) := fun N₁ h1 h2 => by
    ext g
    refine ⟨fun h => ⟨h1 h, ⟨g, h1 h⟩, h, (ef _ _).symm⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [ef g h, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self] at h'
    · exact h'
    · rw [QuotientGroup.ker_mk']; exact fun x hx => h2 hx
  refine ⟨_, inferInstance, inferInstance, ?_, f, hf, ?_, by simpa using key N hN.1.le le_rfl,
    fun N₁ h1 h2 => ⟨_, (nor N₁ h1).map _ (QuotientGroup.mk'_surjective _), key N₁ h1.1.le h2⟩⟩
  · obtain ⟨k, hk⟩ := hN.1.pow
    rintro ⟨g⟩
    exact ⟨k, (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 (hk g g.2)⟩
  · rintro ⟨g⟩
    exact ⟨g, g.2, ef g g.2⟩

def HasWitnesses (D : Pl → Subgroup G) (Bdd : Set Pl → Prop) (K B : Subgroup G) (𝔏 : Set (Subgroup G))
    (safe : Subgroup G → Prop) : Prop :=
  ∀ N ∈ 𝔏, safe N → ∀ S, Bdd S → ∃ Z, Bdd Z ∧ Disjoint Z S ∧ Stab K Z ∧ (∀ w ∈ Z, D w ⊓ B ≤ N) ∧
    ∀ N' ∈ 𝔏, (∀ w ∈ Z, D w ⊓ B ≤ N') → safe N'

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Arith.bdd_iUnion (X : Arith p D I Bdd B Al) {ι : Type} [Finite ι] {Z : ι → Set Pl} (h : ∀ i, Bdd (Z i)) :
    Bdd (⋃ i, Z i) := by
  have := Fintype.ofFinite ι
  simpa using Finset.sup_induction (s := Finset.univ) (f := Z) (p := Bdd) X.bdd_empty
    (fun _ a _ b => X.bdd_union a b) fun i _ => h i

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem Arith.exists_disjoint (X : Arith p D I Bdd B Al) {P : Set Pl → Prop}
    (h : ∀ S, Bdd S → ∃ Z, Bdd Z ∧ Disjoint Z S ∧ P Z) {S : Set Pl} (hS : Bdd S) :
    ∃ Z : ℕ → Set Pl, (∀ i, Bdd (Z i) ∧ Disjoint (Z i) S ∧ P (Z i)) ∧ ∀ i j w, w ∈ Z i → w ∈ Z j → i = j := by
  obtain ⟨Z, h1, h2⟩ := exists_seq_of_forall_finset_exists (fun Z => Bdd Z ∧ Disjoint Z S ∧ P Z) Disjoint fun s hs => by
    obtain ⟨Z, a, b, c⟩ := h _ (X.bdd_union hS (X.bdd_iUnion fun Z : s => (hs Z Z.2).1))
    rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at b
    exact ⟨Z, ⟨a, b.1, c⟩, fun x hx => (b.2 ⟨x, hx⟩).symm⟩
  exact ⟨Z, h1, fun i j w hi hj => le_antisymm (not_lt.1 fun h => Set.disjoint_left.1 (h2 _ _ h) hj hi)
    (not_lt.1 fun h => Set.disjoint_left.1 (h2 _ _ h) hi hj)⟩

variable [Fact p.Prime] {safe : Subgroup G → Prop}
  (X : Arith p D I Bdd B Al) (hBK : B ≤ K) (hB : B ∈ cls p D I K B Al Q) (sB : safe B) (sA : Stab K Al)
  (sQ : Stab K Q) (hQ : Bdd Q) (wit : HasWitnesses D Bdd K B (cls p D I K B Al Q) safe)
include X hBK hB sB sA sQ hQ wit

theorem Arith.cube_lift {Υ : Type} [Group Υ] [Finite Υ] (hΥ : IsPGroup p Υ) {f : G → Υ} (hf : HomOn B f)
    (hN : Adm p D I B Al Q (hf.comap ⊥)) (n : ℕ) :
    ∃ H ≤ B, ∃ F : G → cubeGroup Υ n, HomOn H F ∧ (∀ g ∈ H, (F g).1 ∅ = f g) ∧
      (∀ e ≠ ∅, ∃ N' ∈ cls p D I K B Al Q, safe N' ∧ ∀ g ∈ N', g ∈ H ∧ (F g).1 e = 1) ∧
      ∀ U : Subgroup Υ, U.Normal → hf.comap U ∈ cls p D I K B Al Q → safe (hf.comap U) →
        ∃ N' ∈ cls p D I K B Al Q, safe N' ∧ ∀ g ∈ N', g ∈ H ∧ ∀ e, (F g).1 e ∈ U := by
  obtain ⟨S, hS, uS⟩ := X.ram _ hN.isOpen
  obtain ⟨Z, hZ, dZ⟩ := X.exists_disjoint (wit B hB sB) hS
  choose Z1 Z2 Z3 _ Z5 using hZ
  choose W W1 W2 W3 W4 W5 using fun U : {U // hf.comap U ∈ cls p D I K B Al Q ∧ safe (hf.comap U)} =>
    wit _ U.2.1 U.2.2 S hS
  set T := Q ∪ ((⋃ i : Fin n, Z i) ∪ ⋃ U, W U) with eT
  have hT : Bdd T := X.bdd_union hQ (X.bdd_union (X.bdd_iUnion fun i => Z1 _) (X.bdd_iUnion W1))
  have sT : Stab B T := fun g hg w => by
    simp only [eT, Set.mem_union, Set.mem_iUnion, sQ g (hBK hg) w, Z3 _ g (hBK hg) w, W3 _ g (hBK hg) w]
  let C (w : Pl) (e : Finset (Fin n)) (U : Subgroup Υ) : Prop := (∃ i ∈ e, w ∈ Z i) ∨ ∀ x ∈ D w ⊓ B, f x ∈ U
  let M (w : Pl) : Subgroup (cubeGroup Υ n) :=
    { carrier := {g | ∀ e U, U.Normal → C w e U → g.1 e ∈ U}
      one_mem' := fun _ U _ _ => U.one_mem
      mul_mem' := fun a b e U h c => U.mul_mem (a e U h c) (b e U h c)
      inv_mem' := fun a e U h c => U.inv_mem (a e U h c) }
  have hE : IsPGroup p (cubeGroup Υ n) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hΥ
    exact fun g => ⟨k, Subtype.ext (funext fun e => by simp [← hk])⟩
  obtain ⟨H, hle, hH, F, hF, eF, uF, lF⟩ := X.lift hT sT (H := B)
    ⟨le_rfl, hB.1.isOpen, hB.1.pow, hB.1.unr, fun _ _ => inf_le_right⟩ hE
    ((Pi.evalMonoidHom _ ∅).comp (cubeGroup Υ n).subtype) (fun a => ⟨⟨_, const_mem n a⟩, rfl⟩) M
    (fun w => ⟨fun x hx g e U h c => h.conj_mem _ (hx e U h c) _⟩)
    (fun g hg w x hx e U h c => hx e U h (c.imp (fun ⟨i, a, b⟩ => ⟨i, a, (Z3 i g (hBK hg) w).2 b⟩) fun c y hy => by
      have hy' : g⁻¹ * y * g ∈ B := B.mul_mem (B.mul_mem (B.inv_mem hg) hy.2) hg
      have := h.conj_mem _ (c (g⁻¹ * y * g) ⟨by simpa using X.conj_D g⁻¹ hy.1, hy'⟩) (f g)
      rw [← hf.conj hg hy'] at this
      simpa [mul_assoc] using this)) hf
    (by
      rintro w (h | h | h | h) g hg
      · exact (hN.unr w h hg).2
      · exact (hN.split w h ⟨X.I_le w hg.1, hg.2⟩).2
      · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
        exact (uS w (Set.disjoint_left.1 (Z2 i) h) hg.1).2
      · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
        exact (uS w (Set.disjoint_left.1 (W2 i) h) hg.1).2)
    (fun w _ g hg => by
      by_cases h : ∃ i : Fin n, w ∈ Z i
      · obtain ⟨i, hi⟩ := h
        refine ⟨⟨_, face_mem i (f g)⟩, fun e U _ c => ?_, by simp⟩
        dsimp only
        split_ifs with h
        · exact U.one_mem
        · exact c.resolve_left (fun ⟨j, a, b⟩ => h (Fin.ext (dZ j i w b hi) ▸ a)) g hg
      · exact ⟨⟨_, const_mem n (f g)⟩, fun e U _ c => c.resolve_left (fun ⟨j, _, b⟩ => h ⟨j, b⟩) g hg, rfl⟩)
  have key : ∀ (U : Subgroup Υ) (c : Set (Finset (Fin n))) (Y : Set Pl), U.Normal → Y ⊆ T → Stab K Y →
      (∀ w ∈ Y, ∀ e ∈ c, C w e U) →
      ∃ N' ∈ cls p D I K B Al Q, (∀ w ∈ Y, D w ⊓ B ≤ N') ∧ ∀ g ∈ N', g ∈ H ∧ ∀ e ∈ c, (F g).1 e ∈ U := by
    intro U c Y hU hY sY hC
    have hsub : Q ∪ Y ⊆ T := Set.union_subset Set.subset_union_left hY
    obtain ⟨N', h1, h2⟩ := X.closure (Z := Q ∪ Y) hB.2 sA (fun g hg w => or_congr (sQ g hg w) (sY g hg w))
      ((hH.mono hsub).comap hE hF ((Subgroup.pi c fun _ => U).subgroupOf _)
        (fun w hw g hg => by rw [uF w (.inl hw) g hg]; exact one_mem _)
        (fun w hw g hg e he => lF w (hsub hw) g hg e U hU
          (hw.elim (fun h => .inr fun x hx => bot_le (a := U) (hN.split w h hx).2) fun h => hC w h e he)))
    exact ⟨N', ⟨h1.1.mono Set.subset_union_left, h1.2⟩, fun w hw => h1.1.split w (.inr hw), fun g hg => h2 hg⟩
  refine ⟨H, hle, F, hF, eF, fun e he => ?_, fun U hU a b => ?_⟩
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 he
    obtain ⟨N', h1, h2, h3⟩ := key ⊥ {e | i ∈ e} (Z i) inferInstance
      (fun w hw => .inr (.inl (Set.mem_iUnion.2 ⟨i, hw⟩))) (Z3 i) fun w hw e he => .inl ⟨i, he, hw⟩
    exact ⟨N', h1, Z5 i N' h1 h2, fun g hg => ⟨(h3 g hg).1, (h3 g hg).2 e hi⟩⟩
  · obtain ⟨N', h1, h2, h3⟩ := key U Set.univ (W ⟨U, a, b⟩) hU
      (fun w hw => .inr (.inr (Set.mem_iUnion.2 ⟨_, hw⟩))) (W3 _) fun w hw e _ => .inr fun x hx => (W4 _ w hw hx).2
    exact ⟨N', h1, W5 _ N' h1 h2, fun g hg => ⟨(h3 g hg).1, fun e => (h3 g hg).2 e trivial⟩⟩

theorem Arith.hasMaps : HasMaps p B (cls p D I K B Al Q) safe := by
  intro N hN m
  obtain ⟨Υ, _, _, hΥ, f, hf, sur, rfl, sub⟩ := exists_quotient hBK hN
  choose σ σB fσ using sur
  obtain ⟨n, hn⟩ := cube_identity hΥ m
  obtain ⟨H, hle, F, hF, eF, s1, s2⟩ := X.cube_lift hBK hB sB sA sQ hQ wit hΥ hf hN.1 n
  obtain ⟨r, r1, r2⟩ : ∃ r : G → G, (∀ g, (r g)⁻¹ * g ∈ H) ∧ ∀ g, ∀ h ∈ H, r (g * h) = r g :=
    ⟨fun g => (g : G ⧸ H).out, fun g => QuotientGroup.eq.1 (by simp), fun g h hh => by simp [hh]⟩
  let φ (e : Finset (Fin n)) (g : G) : G := r g * σ ((F ((r g)⁻¹ * g)).1 e)
  have key : ∀ (U : Subgroup Υ) e g, ∀ h ∈ H, (F h).1 e ∈ U → (φ e g)⁻¹ * φ e (g * h) ∈ hf.comap U := by
    intro U e g h hh hU
    have : (φ e g)⁻¹ * φ e (g * h) = (σ ((F ((r g)⁻¹ * g)).1 e))⁻¹ * σ ((F ((r g)⁻¹ * g * h)).1 e) := by
      simp [φ, r2 g h hh, mul_assoc]
    rw [this]
    refine ⟨mul_mem (inv_mem (σB _)) (σB _), ?_⟩
    rw [hf.mul _ (inv_mem (σB _)) _ (σB _), hf.inv (σB _), fσ, fσ, hF.mul _ (r1 g) _ hh]
    simpa using hU
  have e0 : ∀ e g, g⁻¹ * φ e g = ((r g)⁻¹ * g)⁻¹ * σ ((F ((r g)⁻¹ * g)).1 e) := by simp [φ, mul_assoc]
  have mB : ∀ e g, g⁻¹ * φ e g ∈ B := fun e g => by rw [e0]; exact mul_mem (inv_mem (hle (r1 g))) (σB _)
  refine ⟨{e : Finset (Fin n) // e ≠ ∅}, inferInstance, fun e => -(-1) ^ e.1.card, fun e => φ e, fun e => mB e,
    fun e => ?_, fun N₁ h1 h2 h3 => ?_, fun A _ θ hθ g => ?_⟩
  · obtain ⟨N', a, b, c⟩ := s1 e e.2
    exact ⟨N', a, b, fun g h hh => key ⊥ e g h (c h hh).1 (c h hh).2⟩
  · obtain ⟨U, hU, rfl⟩ := sub N₁ h1 h3
    obtain ⟨N', a, b, c⟩ := s2 U hU h1 h2
    exact ⟨N', a, b, fun h hh => ⟨hle (c h hh).1, eF h (c h hh).1 ▸ (c h hh).2 ∅⟩,
      fun e g h hh => key U e g h (c h hh).1 ((c h hh).2 e)⟩
  · have h0 := hθ g (g⁻¹ * φ ∅ g) ⟨mB _ _, by
      rw [e0, hf.mul _ (inv_mem (hle (r1 g))) _ (σB _), hf.inv (hle (r1 g)), fσ, eF _ (r1 g)]; simp⟩
    have : (p : A) ^ m ∣ ∑ e : Finset (Fin n), (-1) ^ e.card * θ (φ e g) :=
      hn _ (F ((r g)⁻¹ * g)).2 A fun a => θ (r g * σ a)
    rw [mul_inv_cancel_left] at h0
    rw [Fintype.sum_eq_add_sum_subtype_ne _ ∅, h0] at this
    simpa using this

end ArtinSoluble.R.Cube
