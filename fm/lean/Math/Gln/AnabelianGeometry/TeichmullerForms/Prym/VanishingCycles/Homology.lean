import Gln.AnabelianGeometry.TeichmullerForms.Prym.VanishingCycles.Graphs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
open MulAction Function

variable {C B G A : Type} [Group G] [MulAction G C] [MulAction G B] [CommGroup A]

theorem stabilizer_smul_le {N : Subgroup G} [normal : N.Normal] {c : C} (h : stabilizer G c ≤ N) (γ : G) :
    stabilizer G (γ • c) ≤ N := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.map_le_iff_le_comap.2 fun δ hδ => normal.conj_mem δ (h hδ) γ

theorem sum_eq_sum_index_mul [Fintype C] [Fintype (orbitRel.Quotient G C)] {r : orbitRel.Quotient G C → C}
    (hr : ∀ v, ⟦r v⟧ = v) {d : C → ℤ} (hd : ∀ (γ : G) c, d (γ • c) = d c) :
    ∑ c, d c = ∑ v, (stabilizer G (r v)).index * d (r v) := by
  classical
  rw [← Finset.sum_fiberwise _ (Quotient.mk (orbitRel G C))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have (c : C) : ⟦c⟧ = v ↔ c ∈ orbit G (r v) := (hr v).congr_right.symm.trans Quotient.eq
  rw [Finset.sum_eq_card_nsmul (b := d (r v)) (by simp [this, mem_orbit_iff, hd]), index_stabilizer,
    ← Set.ncard_coe_finset]
  simp [this]

variable (A) in
def IsHomologyStep (g : ℕ) (K K' : Subgroup G) : Prop := K' ≤ K ∧ ∃ (n : ℕ) (χ : (Fin n → A) →* K →* A),
  Injective χ ∧ (n - 2 : ℤ) = K.index * (2 * g - 2) ∧ ∀ v, K'.subgroupOf K ≤ (χ v).ker

namespace SerreGraph
variable (Γ : SerreGraph C B)

variable (G A) in
structure IsStableCover (degree : C → ℤ) (genus : C → ℕ) : Prop where
  degree_pos : ∀ c, 0 < degree c
  degree_smul : ∀ (γ : G) c, degree (γ • c) = degree c
  degree_eq : ∀ c, degree c = Nat.card (stabilizer G c) * (2 * genus c - 2 + Γ.valence G c)
  cyclic : ∀ b : B, ∃ γ, Subgroup.zpowers γ = stabilizer G b
  generators : ∀ c, ∃ x : Fin (genus c) ⊕ Fin (genus c) → stabilizer G c, ∀ χ : G →* A,
    (∀ b : B, stabilizer G b ≤ χ.ker) → (∀ i, χ (x i) = 1) → stabilizer G c ≤ χ.ker
  relation : ∀ b (χ : G →* A), (∀ a ∉ orbit G b, Γ.source a = Γ.source b → stabilizer G a ≤ χ.ker) →
    stabilizer G b ≤ χ.ker

variable {Γ} [Γ.IsAction G] {degree : C → ℤ} {genus : C → ℕ} {n g m : ℕ}

theorem IsStableCover.unramified (h : Γ.IsStableCover G A degree genus) {T : Set (Γ.Edge G)} (hT : Γ.IsForest T)
    {χ : G →* A} (hχ : ∀ e ∉ T, stabilizer G e.out ≤ χ.ker) (b : B) : stabilizer G b ≤ χ.ker := by
  have same {a b : B} (e : Γ.edge G a = Γ.edge G b) (hb : stabilizer G b ≤ χ.ker) : stabilizer G a ≤ χ.ker := by
    obtain ⟨γ, rfl | rfl⟩ := edge_eq_edge.1 e <;> exact stabilizer_smul_le (by simpa) γ
  by_contra hb
  obtain ⟨b, hb, leaf⟩ := hT {e | ¬stabilizer G e.out ≤ χ.ker} (fun e => not_imp_comm.1 (hχ e))
    ⟨Γ.edge G b, mt (same (by simp)) hb⟩
  exact hb (same (edge_out _) (h.relation b χ fun a ha e => same (edge_out _).symm (not_not.1 (mt (leaf a e) ha))))

variable [Fintype C] [Finite B] [Finite G] [Finite A] [Nontrivial A]

theorem IsStableCover.exists_characters (h : Γ.IsStableCover G A degree genus) {χ : (Fin n → A) →* G →* A}
    (hχ : Injective χ) (hn : ∑ c, degree c = Nat.card G * (n - 2)) (b : B) :
    (∃ (v : _) (f : C → A), (∀ a : B, stabilizer G a ≤ (χ v).ker) ∧ (∀ γ c, f (γ • c) = χ v γ * f c) ∧
      ∀ a, f (Γ.source a) ≠ f (Γ.source (Γ.reverse a)) ↔ Γ.edge G a = Γ.edge G b) ∧
    (0 < genus (Γ.source b) →
      ∃ v, (∀ a : B, stabilizer G a ≤ (χ v).ker) ∧ ¬stabilizer G (Γ.source b) ≤ (χ v).ker) ∧
    (Γ.IsBridgeless G → ∃ v, ¬stabilizer G b ≤ (χ v).ker) := by
  classical
  obtain ⟨T, forest, card, avoids⟩ := exists_spanningTree (Γ.edge G b)
  obtain ⟨r, hr, root⟩ : ∃ r : orbitRel.Quotient G C → C, (∀ v, ⟦r v⟧ = v) ∧ r ⟦Γ.source b⟧ = Γ.source b :=
    ⟨update Quotient.out ⟦Γ.source b⟧ (Γ.source b), fun v => by
      obtain rfl | h := eq_or_ne v ⟦Γ.source b⟧ <;> simp [*], by simp⟩
  choose t ht using fun c : C => mem_orbit_iff.1 (Quotient.exact (hr ⟦c⟧).symm)
  choose y hy using h.cyclic
  choose x hx using h.generators
  let V := (Fin n → A) × (orbitRel.Quotient G C → A)
  let value (γ : G) : V →* A := (χ.flip γ).comp (.fst _ _)
  let f (c : C) : V →* A := value (t c) * (Pi.evalMonoidHom _ ⟦c⟧).comp (.snd _ _)
  have hf (c) (v : V) : f c v = χ v.1 (t c) * v.2 ⟦c⟧ := rfl
  let Φ := (MonoidHom.pi fun e : ↥Tᶜ => value (y e.1.out)).prod <|
    (MonoidHom.pi fun i : Σ w, Fin (genus (r w)) ⊕ Fin (genus (r w)) => value (x _ i.2)).prod <|
      (MonoidHom.pi fun e : Γ.Edge G => f (Γ.source e.out) / f (Γ.source (Γ.reverse e.out))).prod (f (Γ.source b))
  have unramified {v z} (hv : Φ v = (1, z)) : ∀ a : B, stabilizer G a ≤ (χ v.1).ker :=
    h.unramified forest fun e he => hy e.out ▸ Subgroup.zpowers_le.2 (congrArg (·.1 ⟨e, he⟩) hv :)
  have equivariant {v z} (hv : Φ v = (1, 1, z)) (γ c) : f (γ • c) v = χ v.1 γ * f c v := by
    have e : (⟦γ • c⟧ : orbitRel.Quotient G C) = ⟦c⟧ := Quotient.sound ⟨γ, rfl⟩
    rw [hf, hf, e, ← mul_assoc, ← map_mul, mul_left_inj, MonoidHom.eq_iff]
    refine hx (r ⟦c⟧) _ (unramified hv) (fun i => congrArg (·.2.1 ⟨_, i⟩) hv) ?_
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, ht, ← e, ht]
  have jump {v ω} (hv : Φ v = (1, 1, ω, 1)) (a) :
      f (Γ.source a) v = f (Γ.source (Γ.reverse a)) v ↔ ω (Γ.edge G a) = 1 := by
    have : f _ v / f _ v = ω _ := congrArg (·.2.2.1 (Γ.edge G a)) hv
    rw [← this, div_eq_one]
    obtain ⟨γ, e | e⟩ := edge_eq_edge.1 (edge_out (Γ.edge G a)) <;> simp [← e, equivariant hv, eq_comm]
  have injective : Injective Φ := (injective_iff_map_eq_one Φ).2 fun v hv => by
    have one : ∀ c, f c v = 1 := Set.eq_univ_iff_forall.1 <| Γ.connected {c | f c v = 1}
      ⟨Γ.source b, (congrArg (·.2.2.2) hv :)⟩ fun a => ((jump (ω := 1) hv a).2 rfl).symm.trans
    have : χ v.1 = 1 := MonoidHom.ext fun γ => by simpa [one] using (equivariant (z := 1) hv γ (Γ.source b)).symm
    exact Prod.ext ((map_eq_one_iff χ hχ).1 this) (funext (Quotient.ind fun c => by simpa [hf, this] using one c))
  have surjective : Surjective Φ := And.right <| injective.bijective_of_nat_card_le <| by
    simp only [V, Nat.card_prod, Nat.card_fun, ← pow_succ, ← pow_add]
    refine Nat.pow_le_pow_right Nat.card_pos ?_
    have euler : ∑ w, (2 * genus (r w) - 2 + Γ.valence G (r w) : ℤ) = n - 2 := by
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne') ?_
      simp only [← hn, sum_eq_sum_index_mul hr h.degree_smul]
      simp only [h.degree_eq, ← mul_assoc, ← Nat.cast_mul, Subgroup.index_mul_card, Finset.mul_sum]
    have ends := Γ.two_mul_card_edge_le hr
    have := T.ncard_add_ncard_compl
    simp only [Nat.card_sigma, Nat.card_sum, Nat.card_fin, Nat.card_coe_set_eq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, nsmul_eq_mul] at euler ⊢
    omega
  obtain ⟨z, hz⟩ := exists_ne (1 : A)
  refine ⟨?_, fun pos => ?_, fun bridgeless => ?_⟩
  · obtain ⟨v, hv⟩ := surjective (1, 1, Pi.mulSingle (Γ.edge G b) z, 1)
    exact ⟨v.1, (f · v), unramified hv, equivariant hv, by simp [jump hv, Pi.mulSingle_apply, hz]⟩
  · obtain ⟨v, hv⟩ := surjective (1, fun _ => z, 1)
    rw [← root] at pos ⊢
    exact ⟨v.1, unramified hv, fun le =>
      hz ((congrArg (·.2.1 ⟨_, .inl ⟨0, pos⟩⟩) hv :).symm.trans (le (x _ (.inl ⟨0, pos⟩)).2))⟩
  · obtain ⟨v, hv⟩ := surjective (fun _ => z, 1)
    refine ⟨v.1, fun le => hz ((congrArg (·.1 ⟨_, avoids bridgeless⟩) hv).symm.trans ?_)⟩
    change y (Γ.edge G b).out ∈ (χ v.1).ker
    obtain ⟨γ, e | e⟩ := edge_eq_edge.1 (edge_out (Γ.edge G b)) <;> rw [← Subgroup.zpowers_le, hy, ← e] <;>
      exact stabilizer_smul_le (by simpa) γ

variable {K K' : Subgroup G}

omit [Fintype C] [Finite G] in
theorem valence_le (le : K' ≤ K) (b : B) : Γ.valence K (Γ.source b) ≤ Γ.valence K' (Γ.source b) ∧
    (Γ.valence K (Γ.source b) = Γ.valence K' (Γ.source b) →
      ∀ γ ∈ stabilizer K (Γ.source b), γ • b ∈ orbit K' b) := by
  let π : orbitRel.Quotient K' B → orbitRel.Quotient K B := Quotient.map id fun _ _ ⟨γ, h⟩ => ⟨⟨γ, le γ.2⟩, h⟩
  rw [valence, show Quotient.mk (orbitRel K B) = π ∘ Quotient.mk _ from rfl, Set.image_comp]
  exact ⟨Set.ncard_image_le, fun e γ hγ => Quotient.exact <| Set.injOn_of_ncard_image_eq e (Set.toFinite _)
    ⟨γ • b, (source_smul γ b).trans hγ, rfl⟩ ⟨b, rfl, rfl⟩ (Quotient.sound ⟨γ, rfl⟩)⟩

theorem IsStableCover.step (h : Γ.IsStableCover K A degree genus) (hg : ∑ c, degree c = Nat.card G * (2 * g - 2))
    (step : IsHomologyStep A g K K') : Γ.IsBridgeless K' ∧ ∀ b,
      (∀ γ ∈ K', γ • Γ.source b ≠ Γ.source (Γ.reverse b)) ∧
      (0 < genus (Γ.source b) → Γ.valence K (Γ.source b) < Γ.valence K' (Γ.source b)) ∧
      (Γ.IsBridgeless K → ∃ γ ∈ stabilizer K b, γ.1 ∉ K') := by
  obtain ⟨le, n, χ, hχ, hn, ker⟩ := step
  choose coboundary handle ramified using h.exists_characters hχ
    (by rw [hg, hn, ← K.card_mul_index, Nat.cast_mul, mul_assoc])
  let M : Subgroup K := ⨅ v : {v // ∀ a : B, stabilizer K a ≤ (χ v).ker}, (χ v).ker
  have : M.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have free (b : B) : stabilizer K b ≤ M := le_iInf (·.2 b)
  have mem (γ : K') : ⟨γ, le γ.2⟩ ∈ M := Subgroup.mem_iInf.2 fun v => ker v γ.2
  replace handle (b) (hb : stabilizer K (Γ.source b) ≤ M) : genus (Γ.source b) = 0 :=
    Nat.eq_zero_of_not_pos fun pos => let ⟨v, hv, ne⟩ := handle b pos; ne (hb.trans (iInf_le_of_le ⟨v, hv⟩ le_rfl))
  replace coboundary (b) : ∃ f : C → A, (∀ (γ : M) c, f (γ • c) = f c) ∧
      ∀ a, f (Γ.source a) ≠ f (Γ.source (Γ.reverse a)) ↔ Γ.edge K a = Γ.edge K b :=
    let ⟨v, f, hv, hf, h⟩ := coboundary b
    ⟨f, fun γ c => (hf γ c).trans (mul_eq_right.2 (Subgroup.mem_iInf.1 γ.2 ⟨v, hv⟩)), h⟩
  refine ⟨(isBridgeless_of_coboundaries M free coboundary fun b hb => ?_).of_orbit_subset
    fun _ _ ⟨γ, h⟩ => ⟨⟨_, mem γ⟩, h⟩, fun b => ⟨fun γ hγ e => ?_, fun pos => ?_, fun hK => ?_⟩⟩
  · have := pos_of_mul_pos_right ((h.degree_pos (Γ.source b)).trans_eq (h.degree_eq _)) (Nat.cast_nonneg _)
    have := handle b hb
    omega
  · obtain ⟨f, hf, h⟩ := coboundary b
    exact (h b).2 rfl (e ▸ (hf ⟨_, mem ⟨γ, hγ⟩⟩ _).symm)
  · refine (valence_le le b).1.lt_of_ne fun e => pos.ne' (handle b fun γ hγ => ?_)
    obtain ⟨δ, hδ⟩ := (valence_le le b).2 e γ hγ
    exact (M.mul_mem_cancel_left (inv_mem (mem δ))).1 (free b ((mul_smul ..).trans (inv_smul_eq_iff.2 hδ.symm)))
  · obtain ⟨v, hv⟩ := ramified b hK
    exact SetLike.not_le_iff_exists.1 fun h => hv (le_trans h (ker v))

theorem le_of_tower (h : ∀ K : Subgroup G, ∃ genus, Γ.IsStableCover K A degree genus)
    (hg : ∑ c, degree c = Nat.card G * (2 * g - 2)) {K : ℕ → Subgroup G}
    (step : ∀ i ≤ m, IsHomologyStep A g (K i) (K (i + 1))) (b : B) :
    m ≤ (K (m + 1)).relIndex (stabilizer G b) ∧ m ≤ Γ.valence (K (m + 1)) (Γ.source b) ∧
      m * Nat.card (stabilizer (K (m + 1)) (Γ.source b)) ≤ degree (Γ.source b) := by
  choose genus h using h
  induction m with
  | zero => simpa using ((h ⊥).degree_pos _).le
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun i hi => step i (by omega)
    have le := (step _ le_rfl).1
    obtain ⟨-, handle, ramified⟩ := ((h _).step hg (step _ le_rfl)).2 b
    obtain ⟨γ, hγ, new⟩ := ramified ((h _).step hg (step m (by omega))).1
    refine ⟨h₁.trans_lt (Subgroup.index_strictAnti
      ⟨fun _ hδ => le hδ, fun ge => new (@ge ⟨γ, hγ⟩ γ.2)⟩), ?_, ?_⟩
    · rw [(h (K (m + 1))).degree_eq, mul_comm] at h₃
      have := le_of_mul_le_mul_left h₃ (Nat.cast_pos.2 Nat.card_pos)
      have := (Γ.valence_le le b).1
      omega
    · have lt : Nat.card (stabilizer (K (m + 1 + 1)) (Γ.source b)) < Nat.card (stabilizer (K (m + 1)) (Γ.source b)) := by
        rw [← Subgroup.card_map_of_injective (Subgroup.inclusion_injective le)]
        refine Set.ncard_lt_ncard (s := SetLike.coe (Subgroup.map _ _)) (t := SetLike.coe (stabilizer _ _))
          ⟨by rintro _ ⟨δ, hδ, rfl⟩; exact hδ, fun ge => ?_⟩
        obtain ⟨δ, -, rfl⟩ := ge (Γ.stabilizer_le_source hγ)
        exact new δ.2
      have pos := (h ⊥).degree_pos (Γ.source b)
      obtain ⟨d, hd⟩ := Dvd.intro _ ((h (K (m + 1 + 1))).degree_eq (Γ.source b)).symm
      rw [hd] at h₃ pos ⊢
      zify at lt
      have := pos_of_mul_pos_right pos (Nat.cast_nonneg _)
      rw [mul_comm]
      gcongr
      exact lt_of_mul_lt_mul_right (a := (_ : ℤ)) (b := m) (h₃.trans_lt (by nlinarith)) (Nat.cast_nonneg _)

end SerreGraph
end MainClauses.AnabelianReciprocity.Forms.Prym.VanishingCycles
