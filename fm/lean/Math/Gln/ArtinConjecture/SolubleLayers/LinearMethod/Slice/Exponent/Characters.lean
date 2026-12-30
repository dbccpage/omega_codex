import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.AuxiliaryCharacter
noncomputable section
namespace ArtinSoluble.G.Can.Exp.SliceExponent₂
open R
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O]
section
variable {D : Setting p} {L : D.Layer} {x z : L.Gal →* Oˣ}

variable (O L) in
def omG : L.Gal →* Oˣ := (Units.map (Int.castRingHom O).toMonoidHom).comp L.ωGal

theorem quadraticCharacter_sigma : omG O L (sg L) = -1 := by ext; simp [omG, sg]

theorem quadraticCharacter_toGal_eq_one_iff (g : D.GK) : omG O L (L.toGal g) = 1 ↔ ↑g ∈ D.Kω := by
  rw [D.mem_Kω, and_iff_right (show ↑g ∈ D.K from g.2), Units.ext_iff]
  exact Int.cast_eq_one.trans Units.val_eq_one

variable (O) in
theorem quadraticCharacter_eq_one_or_mul_sigma (g) : omG O L g = 1 ∨ omG O L (g * sg L) = 1 := by
  rw [map_mul, quadraticCharacter_sigma]
  refine (Int.units_eq_one_or (L.ωGal g)).imp ?_ ?_ <;> intro h <;> ext <;> simp [omG, h]

variable (O L) in
theorem exists_pow : ∃ k, ∀ g, omG O L g = 1 → g ^ p ^ k = 1 :=
  L.exists_pow_toGal_eq_one.imp fun _ h => L.toGal_surjective.forall.2 fun g e => h g ((quadraticCharacter_toGal_eq_one_iff g).1 e)

theorem pow_eq_one_of_apply_sigma_eq_one {n : ℕ} (hn : ∀ g, omG O L g = 1 → g ^ n = 1) (h : x (sg L) = 1) (g) : x g ^ n = 1 := by
  rcases quadraticCharacter_eq_one_or_mul_sigma O g with e | e <;> simpa [h] using congrArg x (hn _ e)

theorem exists_branch (x : L.Gal →* Oˣ) : ∃ (y : L.Gal →* Oˣ) (b : Bool), y (sg L) = 1 ∧ x = y * cond b (omG O L) 1 := by
  rcases (Units.inv_eq_self_iff (x (sg L))).1 (inv_eq_of_mul_eq_one_left (by rw [← map_mul, involution_mul_self, map_one])) with e | e
  exacts [⟨x, false, e, by simp⟩, ⟨x / omG O L, true, by simp [e, quadraticCharacter_sigma], by simp⟩]

theorem exists_even (x : L.Gal →* Oˣ) : ∃ y : L.Gal →* Oˣ, y (sg L) = 1 ∧ ∀ g ∈ (omG O L).ker, y g = x g := by
  obtain ⟨y, b, e, rfl⟩ := exists_branch x
  exact ⟨y, e, fun g (hg : _ = _) => by cases b <;> simp [hg]⟩

variable (O) in
theorem fix_Kω : Fix D.Kω (omG O L).ker := ⟨fun _ h => (D.mem_Kω.1 h).1, fun g => (quadraticCharacter_toGal_eq_one_iff g).symm⟩

theorem map_sg_eq_one_of_pow_eq_one {k : ℕ} (h : ∀ g, x g ^ p ^ k = 1) : x (sg L) = 1 :=
  (pow_eq_one_iff_of_coprime (Nat.coprime_two_left.2 D.p_odd.pow)).1 ⟨by rw [sq, ← map_mul, involution_mul_self, map_one], h _⟩

theorem branch_apply_sigma_eq_iff (e : x (sg L) = 1) (e' : z (sg L) = 1) (b b') :
    (x * cond b (omG O L) 1) (sg L) = (z * cond b' (omG O L) 1) (sg L) ↔ b = b' := by
  cases b <;> cases b' <;> simp [e, e', quadraticCharacter_sigma]

theorem eq_on_ker (e : z (sg L) = 1) : (∀ g ∈ (omG O L).ker, x g = z g) ↔ ∃ b, z * cond b (omG O L) 1 = x := by
  have k (z : L.Gal →* Oˣ) (b g) (h : omG O L g = 1) : (z * cond b (omG O L) 1) g = z g := by cases b <;> simp [h]
  refine ⟨fun h => ?_, fun ⟨b, h⟩ => h ▸ k z b⟩
  obtain ⟨x, b, e', rfl⟩ := exists_branch x
  refine ⟨b, congrArg (· * _) (MonoidHom.ext fun g => ?_)⟩
  rcases quadraticCharacter_eq_one_or_mul_sigma O g with m | m <;> simpa [e, e'] using (h _ m).symm.trans (k _ _ _ m)

open Classical in
def byBranch {α : Type} (f : Bool → (L.Gal →* Oˣ) → α) (x : L.Gal →* Oˣ) : α :=
  if x (sg L) = 1 then f false x else f true (x / omG O L)

theorem byBranch_mul {α : Type} (f : Bool → (L.Gal →* Oˣ) → α) (e : x (sg L) = 1) (b) :
    byBranch f (x * cond b (omG O L) 1) = f b x := by
  cases b <;> simp [byBranch, e, quadraticCharacter_sigma]

theorem val_branch (x : L.Gal →* Oˣ) (b g) : ((x * cond b (omG O L) 1) g : O) = x g * (L.branchGal b g : ℤ) := by
  cases b <;> simp [Setting.Layer.branchGal, omG]

theorem comp_branch {L' : D.Layer} (le : L' ≤ L) (x : L.Gal →* Oˣ) (b) :
    (x * cond b (omG O L) 1).comp (Setting.Layer.res le) = x.comp (Setting.Layer.res le) * cond b (omG O L') 1 := by
  cases b <;> ext <;> simp [omG]

theorem exists_aux (M : D.Layer) (P : Finset D.Probe) (hP : ∀ q ∈ P, q.w.Split D.K D.Kω) (n : ℕ) :
    ∃ (Y : D.Layer) (τ : D.GK), Y.IsAnticyclotomic₂ ∧ ↑τ ∈ M.U ∧ (∀ (O : Type) [CommRing O] [IsDomain O] [Roots O],
      ∃ y : Y.Gal →* Oˣ, IsPrimitiveRoot (y (Y.toGal τ)) (p ^ n) ∧ ∀ g, y g ^ p ^ n = 1) ∧
      (∀ q ∈ P, q.w.Split D.K Y.U) ∧ ∀ L, M ≤ L → L.Abelian → L.Safe → (L ⊓ Y).Safe := by
  obtain ⟨T, hT, sT, -⟩ := Fld.exists_level (PlaceDescent.bdd_range fun q : P => q.1.w)
  obtain ⟨v, ov, -, gd, out, ev, hI, -⟩ := D.plenty_good.exists_prime le_rfl (hT.mono le_top).1 (one_mem _) M.U
  have np : ∀ g : 𝔾 p, g • v.w ∉ pPlaces p := fun g h => out g (hT.2 h)
  obtain ⟨T', hT', sT', -⟩ := Fld.exists_level (PlaceDescent.bdd_union hT.finite (PlaceDescent.bdd_range fun _ : Unit => v.w))
  obtain ⟨Z, a, fu, ha, a0, a1⟩ := D.plenty_good.grunwaldWang_ramified (Z := v.w.prime D.Kc) (hT'.mono le_top) n
    (by rintro g hg _ ⟨k, hk, rfl⟩; exact ⟨g * k, mul_mem hg hk, mul_smul _ _ _⟩)
    (by rintro _ ⟨g, -, rfl⟩; exact hT'.stable g trivial _ (sT' (.inr ⟨(), rfl⟩)))
    (by
      rintro _ ⟨g, hg, rfl⟩
      have nm := IsLayer.conj_mem (D := D) (.inl rfl)
      refine ⟨D.plenty_good.smul g hg _ gd, by simpa using ov.moving, .inr (((ov.isFrob.conj (g := g) (L := D.K.toSubgroup)
        fun x => ⟨fun h => by simpa [mul_assoc] using nm _ (inv_mem hg) _ h, nm g hg x⟩).isDeep_iff (np g)).2 (by simp [ev]))⟩)
  obtain ⟨τ, hτ, aτ⟩ := a1 _ ⟨1, one_mem _, rfl⟩
  let ν : D.GK →ₜ* Multiplicative (ZMod (p ^ n)) := ⟨.mk' (fun g => .ofAdd (a g)) ha.map_mul, ha.continuous⟩
  obtain ⟨Y, an, hY⟩ := LayerTower.exists_layer rfl ν (fun g => ha.conj g _ rfl) fun w _ hw => ha.unram w (by
    rintro (⟨g, hg, rfl⟩ | h)
    exacts [hw (D.plenty_good.smul g hg _ gd), hw (fu.mem w h)])
  have gen : ∀ g, ν g = ν τ ^ (a g).val := fun g => show a g = (a g).val • a τ by simp [aτ]
  have pr : IsPrimitiveRoot (ν τ) (p ^ n) := IsPrimitiveRoot.iff_orderOf.2 ((congrArg addOrderOf aτ).trans (ZMod.addOrderOf_one _))
  refine ⟨Y, τ, an, hI 1 hτ, fun O _ _ _ => ?_, fun q hq g hg => (hY ⟨g, hg.2⟩).2 ⟨hP q hq hg, a0 q.w ⟨sT' (.inl (sT ⟨⟨q, hq⟩, rfl⟩)),
      fun ⟨k, _, hk⟩ => out k (sT ⟨⟨q, hq⟩, hk.symm⟩)⟩ _ hg.1⟩, fun L le ab sf => (ab.inf an.abelian).safe_iff.2 fun g hg => ?_⟩
  · let e : Multiplicative (ZMod (p ^ n)) ≃* rootsOfUnity (p ^ n) O :=
      mulEquivOfCyclicCardEq ((Nat.card_zmod _).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm)
    exact ⟨((Subgroup.subtype _).comp e.toMonoidHom).comp (QuotientGroup.lift Y.sub ν.toMonoidHom fun g h => ((hY g).1 h).2),
      pr.map_of_injective (f := (Subgroup.subtype _).comp e.toMonoidHom) (Subtype.val_injective.comp e.injective), fun g => (e _).2⟩
  obtain ⟨l, hl, -, el⟩ := sf g hg
  let l' : D.GK := ⟨l, L.le_K hl⟩
  have h1 : ↑(l' / τ ^ (a l').val) ∈ L.U := div_mem hl (pow_mem (le (hI 1 hτ)) _)
  exact ⟨_, ⟨h1, (hY _).2 ⟨L.le_Kω h1, by rw [map_div, map_pow, ← gen, div_self']⟩⟩,
    by simp [l', el, Place.eps_eq_one_of_mem_I (np 1) hτ]⟩

end

open ArtinSoluble.L.SliceTheory (ofGal)
variable {D : ArtinSoluble.L.Setting p} {L : D.Layer} {x z : L.Gal →* Oˣ} {M M' : LimitField p} {N N' : Subgroup L.Gal}

def ch (x : L.Gal →* Oˣ) : 𝔾 p → O := ofGal L fun g => x g

theorem inflatedCharacter_apply (x : L.Gal →* Oˣ) {g} (h : g ∈ D.K) : ch x g = x (L.toGal ⟨g, h⟩) := dif_pos h

theorem inflatedCharacter_eq_one_of_mem (x : L.Gal →* Oˣ) {g} (h : g ∈ L.U) : ch x g = 1 := by
  rw [inflatedCharacter_apply x (L.le_K h), L.toGal_eq_one.2 h, map_one, Units.val_one]

theorem inflatedCharacter_one : ch (1 : L.Gal →* Oˣ) = 1 := by ext; simp [ch, ofGal]

theorem inflatedCharacter_mul (x z : L.Gal →* Oˣ) : ch x * ch z = ch (x * z) := by ext g; by_cases h : g ∈ D.K <;> simp [ch, ofGal, h]

theorem inflatedCharacter_toHomUnits_pow (x : L.Gal →* O) (m : ℕ) : ch (x.toHomUnits ^ m) = ofGal L x ^ m := by
  ext g; by_cases h : g ∈ D.K <;> simp [ch, ofGal, h]

theorem inflatedCharacter_congr (h : Fix M N) (e : ∀ g ∈ N, x g = z g) : ∀ g ∈ M, ch x g = ch z g :=
  fun g hg => by simp only [inflatedCharacter_apply _ (h.le hg), e _ ((h.mem ⟨g, h.le hg⟩).1 hg)]

theorem isFin_inflatedCharacter (le : M ≤ D.K) (T : ArtinSoluble.L.KuriharaNumbers.KuriharaLevel M) (u : UnramOutside D.K L.U T.S) (h : x (sg L) = 1 ∨ M ≤ D.Kω) :
    T.IsFin (ch x) := by
  obtain ⟨k, hk⟩ := exists_pow O L
  let f : M.toSubgroup →* Oˣ := (x.comp L.toGal).comp (Subgroup.inclusion le)
  have h1 (g) : f g ^ p ^ k = 1 := h.elim (pow_eq_one_of_apply_sigma_eq_one hk · _) fun h => by
    change x (L.toGal ⟨g, _⟩) ^ _ = 1
    rw [← map_pow, hk _ ((quadraticCharacter_toGal_eq_one_iff _).2 (h g.2)), map_one]
  have h2 : L.U.toSubgroup.subgroupOf M.toSubgroup ≤ f.ker := fun g m => (congrArg x ((L.toGal_eq_one (g := ⟨g, le g.2⟩)).2 m)).trans (map_one x)
  refine ⟨(Units.coeHom O).comp (QuotientGroup.lift (clKer M.toSubgroup T.S) f (sInf_le
    ⟨Subgroup.isOpen_mono h2 (L.U.isOpen.preimage continuous_subtype_val), Abelianization.commutator_subset_ker f,
      ⟨k, fun g => (map_pow f _ _).trans (h1 g)⟩, fun w hw g m => h2 (u w hw ⟨m, le g.2⟩)⟩)), k,
    MonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => congrArg Units.val (h1 g)), fun g m => ?_⟩
  rw [cl_of_mem (K := M.toSubgroup) m, inflatedCharacter_apply x (le m)]; rfl

variable (O) in
theorem dual [Roots O] (ab : L.Abelian) (f : Fix M N) (f' : Fix M' N') (le : N' ≤ N) (k : M ≤ D.Kω) :
    ∃ (σ : Type) (_ : Fintype σ) (e : σ → L.Gal →* Oˣ), ArtinSoluble.L.SliceTheory.Dual M M' (fun s => ch (e s)) ∧
      (∀ z s, ∀ g ∈ N', (z * e s) g = z g) ∧ ∀ z x : L.Gal →* Oˣ, (∀ g ∈ N', x g = z g) → ∃ s, ∀ g ∈ N, (z * e s) g = x g := by
  let _ : CommGroup L.Gal := { mul_comm := ab.mul_comm }
  obtain ⟨σ, _, e, h1, h2, h3, h4⟩ := exists_reps O N N'
  have idx : M'.toSubgroup.relIndex M = N'.relIndex N := by
    rw [← Subgroup.relIndex_subgroupOf (L := D.K.toSubgroup) f.le,
      show M.toSubgroup.subgroupOf D.K.toSubgroup = N.comap L.toGal from Subgroup.ext f.mem,
      show M'.toSubgroup.subgroupOf D.K.toSubgroup = N'.comap L.toGal from Subgroup.ext f'.mem,
      Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective L.toGal_surjective]
  refine ⟨σ, inferInstance, e, ⟨f'.mono f le, ?_, h1.trans idx.symm, fun s g hg l hl => ?_,
    fun s g hg => (inflatedCharacter_apply _ (f'.le hg)).trans (congrArg Units.val (h2 s _ ((f'.mem _).1 hg))),
    fun s s' k => h3 s s' (L.toGal_surjective.forall.2 fun g hg => Units.ext ?_)⟩, fun z s g m => by simp [h2 s g m],
    fun z x k => (h4 (x / z) fun g m => by simp [k g m]).imp fun s k g m => by simp [k g m]⟩
  · rw [h1]
    refine IsPGroup.index (fun ⟨g, hg⟩ => L.exists_pow_toGal_eq_one.imp fun n hn => Subtype.ext ?_) _
    obtain ⟨g, rfl⟩ := L.toGal_surjective g
    exact hn g (k ((f.mem g).2 hg))
  · rw [inflatedCharacter_apply _ (f.le hg), inflatedCharacter_apply _ (f.le hl), inflatedCharacter_apply _ (f.le (mul_mem hg hl)), ← Units.val_mul, ← map_mul]; rfl
  · simpa only [inflatedCharacter_apply _ g.2] using k g ((f.mem g).2 hg)

end ArtinSoluble.G.Can.Exp.SliceExponent₂
