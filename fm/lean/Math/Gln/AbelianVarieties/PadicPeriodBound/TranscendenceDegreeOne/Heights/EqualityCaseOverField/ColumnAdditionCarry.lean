import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.ER
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx TN
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
section
variable {I C S : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [CommRing S]
def affineColumnMap (t : Matrix C C S) : Aff I C S →* Aff I C S where
  toFun h := ⟨h.a, h.b * t⟩
  map_one' := Aff.ext rfl (Matrix.zero_mul _)
  map_mul' _ _ := Aff.ext rfl (by simp [Matrix.add_mul, Matrix.mul_assoc])
def phi {x y : C} (h : x ≠ y) (u : S) : (Aff I C S)ˣ ≃* (Aff I C S)ˣ := MonoidHom.toMulEquiv (Units.map (affineColumnMap (1 + single x y u))) (Units.map (affineColumnMap (1 - single x y u)))
  (MonoidHom.ext fun q => Units.ext (Aff.ext rfl (by
    show q.1.b * _ * _ = q.1.b
    rw [Matrix.mul_assoc]; simp [Matrix.add_mul, Matrix.mul_sub, single_mul_single_of_ne _ _ _ _ h.symm])))
  (MonoidHom.ext fun q => Units.ext (Aff.ext rfl (by
    show q.1.b * _ * _ = q.1.b
    rw [Matrix.mul_assoc]; simp [Matrix.sub_mul, Matrix.mul_add, single_mul_single_of_ne _ _ _ _ h.symm])))
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {j : ℕ}
variable (c j) in
def cz (s : Bool × Fin (c.J j)) (ω : NameSampleSpace) : ℤ := cond s.1 (c.ξ j ((), s.2) ω) (iv (coord (c.μ' j) (c.nl j (.inr s.2))) ω)
variable (c j) in
def cn' (s : Bool × Fin (c.J j)) : Name := cond s.1 (nm (c.μ () j) (c.nc j ((), s.2))) (nm (c.μ' j) (c.nl j (.inr s.2)))
variable (c j) in
def ColumnNameSet : Finset Name := Finset.univ.image (cn' c j)
theorem columnName_mem_columnNameSet (s) : cn' c j s ∈ ColumnNameSet c j := Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem columnValue_congr {s} {ω ω' : NameSampleSpace} (h : ω (cn' c j s) = ω' (cn' c j s)) : cz c j s ω = cz c j s ω' := by
  obtain ⟨_ | _, s⟩ := s <;> exact congrArg (fun x : ZMod _ => (x.val : ℤ)) (co_eq h)
theorem registerIndexMap_injective : Function.Injective (cn' c j) := by
  rintro ⟨_ | _, s⟩ ⟨_ | _, s'⟩ h <;> replace h := congrArg Prod.snd h
  exacts [congrArg _ (Sum.inr_injective ((c.nl j).injective h)), (c.nl_ne_nc j _ _ h).elim, (c.nl_ne_nc j _ _ h.symm).elim,
    congrArg (Prod.mk true ·.2) ((c.nc j).injective h)]
theorem column_name_ne_letter_name (e s) : cn' c j s ≠ nm (l ^ c.ν j) (c.nl j (.inl e)) := by
  obtain ⟨_ | _, s⟩ := s <;> intro h <;> replace h := congrArg Prod.snd h
  exacts [Sum.inr_ne_inl ((c.nl j).injective h), c.nl_ne_nc j _ _ h.symm]
theorem letter_name_notMem_column_names (e) : nm (l ^ c.ν j) (c.nl j (.inl e)) ∉ ColumnNameSet c j := fun h => let ⟨s, _, h⟩ := Finset.mem_image.1 h; column_name_ne_letter_name e s h
theorem columnNames_subset_base : ColumnNameSet c j ⊆ Base (c := c) j := fun a h => by
  obtain ⟨⟨_ | _, s⟩, -, rfl⟩ := Finset.mem_image.1 h
  exacts [Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ((), s)))]
variable (c j) in
def ColumnResidueVector (ω : NameSampleSpace) (e : c.LevelRowIndex j) : c.Zn j := c.LetterResidueMap j e ω
def On' (g : Ren) (a : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (c.Zn j)) (f : NameSampleSpace → c.LevelRowIndex j → c.Zn j) : Prop :=
  (∀ ω x, (∀ e, x ≠ nm (l ^ c.ν j) (c.nl j (.inl e))) → g.1 ω x = ω x) ∧ ∀ ω, ColumnResidueVector c j (g.1 ω) = a *ᵥ ColumnResidueVector c j ω + f ω
theorem On'.uniq (two : 2 ≤ l ^ c.ν j) {g g' a f} (h : On' (c := c) (j := j) g a f) (h' : On' g' a f) : g = g' :=
  Subtype.ext (Equiv.ext fun ω => funext fun x => by
    by_cases z : ∃ e, x = nm (l ^ c.ν j) (c.nl j (.inl e))
    · obtain ⟨e, rfl⟩ := z
      exact coord_inj two (congrFun ((h.2 ω).trans (h'.2 ω).symm) e)
    · exact (h.1 ω x (not_exists.1 z)).trans (h'.1 ω x (not_exists.1 z)).symm)
theorem On'.mul {g g' a a' f f'} (h : On' (c := c) (j := j) g a f) (h' : On' g' a' f') (d : DependsOn f (ColumnNameSet c j : Set Name)) :
    On' (g * g') (a * a') fun ω => a *ᵥ f' ω + f ω := ⟨fun ω x z => (h.1 _ x z).trans (h'.1 ω x z), fun ω => (h.2 (g'.1 ω)).trans (by
  rw [h'.2, d (y := ω) fun x m => h'.1 ω x fun e z => letter_name_notMem_column_names e (z ▸ m), mulVec_add, mulVec_mulVec, add_assoc])⟩
theorem on_conj {r : Ren} (k : Renaming r.1 (ColumnNameSet c j)) (h : (c.AffineMapsAtLevel j)ˣ) : On' (r * c.π j h * r⁻¹) h.1.a fun ω => h.1.b *ᵥ fun s => (variableMap₂ r (cz c j s) ω : ℤ) :=
  have a := fun ω => (c.π_eq j h ω).2
  have z : ∀ ω, ColumnResidueVector c j (r.1 ω) = ColumnResidueVector c j ω := fun ω => funext fun e => co_eq ((rn_iff.1 k).1 _ _ (letter_name_notMem_column_names e))
  ⟨fun ω x h => if m : x ∈ ColumnNameSet c j then ((rn_iff.1 k).2 _ _ (fun x m => a (r.1.symm ω) x fun e z => letter_name_notMem_column_names e (z ▸ m)) x m).trans (congrFun (r.1.apply_symm_apply ω) x)
    else ((rn_iff.1 k).1 _ x m).trans ((a _ x h).trans ((rn_iff.1 k.inv).1 _ x m)), fun ω => (z _).trans ((c.π_eq j h (r.1.symm ω)).1.trans (by
      rw [← congrArg (ColumnResidueVector c j) (r.1.apply_symm_apply ω), z]; rfl))⟩
theorem on_pi (h : (c.AffineMapsAtLevel j)ˣ) : On' (c.π j h) h.1.a fun ω => h.1.b *ᵥ fun s => cz c j s ω := ⟨fun ω => (c.π_eq j h ω).2, fun ω => (c.π_eq j h ω).1⟩
theorem carry_dependsOn_column_names (s) : DependsOn (cz c j s) (ColumnNameSet c j : Set Name) := fun _ _ z => columnValue_congr (z _ (columnName_mem_columnNameSet s))
theorem dependsOn_columnNames_rename {r : Ren} (k : Renaming r.1 (ColumnNameSet c j)) {Γ} {Y : NameSampleSpace → Γ} (d : DependsOn Y (ColumnNameSet c j : Set Name)) : DependsOn (variableMap₂ r Y) (ColumnNameSet c j : Set Name) := by
  simpa using dependsOn_rename_union k d
structure Shf (r : Ren) (x : Fin (c.J j)) (Y D : NameSampleSpace → ℤ) (J : Finset Name) : Prop where
  off : ∀ ω a, a ≠ cn' c j (true, x) → r.1 ω a = ω a
  rn : Renaming r.1 J
  eq : ∀ s ω, variableMap₂ r (cz c j s) ω = cz c j s ω + if s = (true, x) then Y ω + c.μ () j * D ω else 0
  dep : DependsOn D (J : Set Name)
  pr : ∀ T : ℕ, 0 < T → (∀ ω, |Y ω| * T ≤ c.μ () j) → JetTheory.pr (D · ≠ 0) ≤ 2 / T
theorem exists_shift_of_dependsOn (two : 2 ≤ c.μ () j) (x) {Y : NameSampleSpace → ℤ} {J : Finset Name} (d : DependsOn Y (J : Set Name)) (o : cn' c j (true, x) ∉ J) :
    ∃ r D, Shf r x Y D (insert (cn' c j (true, x)) J) := by
  have : NeZero (c.μ () j) := ⟨by omega⟩
  obtain ⟨r, a, b⟩ := ex_eq (σ := Unit) (β := fun _ => c.μ () j) (e := fun _ => c.nc j ((), x)) (fun _ => two) (fun _ _ _ => rfl) d (fun _ => o)
    fun y => Equiv.addRight fun _ => (y : ZMod _)
  have ad : Add (fun _ : Unit => c.μ () j) (fun _ => c.nc j ((), x)) (fun ω _ => Y ω) r := ⟨a, b⟩
  have rn : Renaming r.1 (insert (cn' c j (true, x)) J) := rn_of (fun _ => two) (fun _ => Finset.mem_insert_self _ _) a fun ω ω' e y => by
    rw [ad.2 ω y, ad.2 ω' y, co_eq (e _ (Finset.mem_insert_self _ _))]
    exact congrArg (fun t : ℤ => _ + (t : ZMod (c.μ () j))) (d fun n m => e n (Finset.mem_insert_of_mem m))
  have dv : ∀ ω, (c.μ () j : ℤ) ∣ variableMap₂ r (cz c j (true, x)) ω - cz c j (true, x) ω - Y ω := fun ω => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
    have : variableMap₂ r (coord (c.μ () j) (c.nc j ((), x))) ω = coord (c.μ () j) (c.nc j ((), x)) ω + (Y ω : ZMod (c.μ () j)) := ad.2 ω ()
    show ((((variableMap₂ r (coord (c.μ () j) (c.nc j ((), x))) ω).val : ℤ) - ((coord (c.μ () j) (c.nc j ((), x)) ω).val : ℤ) - Y ω : ℤ) : ZMod (c.μ () j)) = 0
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, this]; ring)
  have dx : DependsOn (cz c j (true, x)) ((insert (cn' c j (true, x)) J : Finset Name) : Set Name) := fun _ _ z => columnValue_congr (z _ (Finset.mem_insert_self _ _))
  refine ⟨r, fun ω => (variableMap₂ r (cz c j (true, x)) ω - cz c j (true, x) ω - Y ω) / c.μ () j, fun ω n h => a ω n fun _ => h, rn, fun s ω => ?_, fun ω ω' z => ?_, fun T p h => ?_⟩
  · split_ifs with e
    · rw [e, Int.mul_ediv_cancel' (dv ω)]; ring
    · exact (columnValue_congr (off_symm.2 a _ _ fun _ => registerIndexMap_injective.ne e)).trans (add_zero _).symm
  · simp only [dx z, d fun n m => z n (Finset.mem_insert_of_mem m), dependsOn_rename_union rn dx fun n m => z n (by simpa using m)]
  · refine le_trans (JetTheory.Vars.prob_mono₄ fun ω q => ⟨(), fun e => q ?_⟩) ((ad.pr (fun _ => two) p fun ω _ => h ω).trans_eq (by simp))
    rw [show variableMap₂ r (cz c j (true, x)) ω = cz c j (true, x) ω + Y ω from e]; simp
theorem Shf.mono {r x Y D J} (h : Shf (c := c) (j := j) r x Y D J) (s : J ⊆ ColumnNameSet c j) : Shf r x Y D (ColumnNameSet c j) :=
  ⟨h.off, rn_iff.2 ⟨fun ω n m => (rn_iff.1 h.rn).1 ω n (mt (@s n) m), fun ω ω' z n m => if q : n ∈ J then (rn_iff.1 h.rn).2 _ _ (fun a p => z a (s p)) n q else
    ((rn_iff.1 h.rn).1 _ n q).trans ((z n m).trans ((rn_iff.1 h.rn).1 _ n q).symm)⟩, h.eq, fun _ _ z => h.dep fun n m => z n (s m), h.pr⟩
def tw (x y : Fin (c.J j)) (q : (c.AffineMapsAtLevel j)ˣ) : (c.AffineMapsAtLevel j)ˣ := Aff.tr ((c.μ () j : c.Zn j) • (q⁻¹.1.a * q.1.b * single (true, x) (true, y) (1 : c.Zn j)))
theorem conj_pi (two : 2 ≤ l ^ c.ν j) (sq : l ^ c.ν j ∣ c.μ () j ^ 2) {r r' x y i D D'} {u : ℕ} (h : Shf (c := c) (j := j) r x (fun ω => u * cz c j (false, i) ω) D (ColumnNameSet c j))
    (h' : Shf r' y D D' (ColumnNameSet c j)) (p : (true, x) ≠ (false, i)) (q : (c.AffineMapsAtLevel j)ˣ) :
    r * c.π j q * r⁻¹ = c.π j (phi p (u : c.Zn j) q) * (r' * c.π j (tw x y q) * r'⁻¹ * c.π j (tw x y q)⁻¹) := by
  have z : (c.μ () j : c.Zn j) * c.μ () j = 0 := by rw [← pow_two, ← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).2 sq
  have a := (on_pi (phi p (u : c.Zn j) q)).mul ((on_conj h'.rn (tw x y q)).mul (on_pi (tw x y q)⁻¹) fun _ _ e => by simp only [fun s => dependsOn_columnNames_rename h'.rn (carry_dependsOn_column_names s) e])
    fun _ _ e => by simp only [fun s => carry_dependsOn_column_names s e]
  refine (on_conj h.rn q).uniq two ?_
  convert a using 1
  · exact (mul_one _).symm.trans (congrArg _ (mul_one _).symm)
  funext ω
  have i1 : q.1.a * q⁻¹.1.a = 1 := congrArg Aff.a q.mul_inv
  have e : ∀ {r x Y D}, Shf (c := c) (j := j) r x Y D (ColumnNameSet c j) → (fun s => ((variableMap₂ r (cz c j s) ω : ℤ) : c.Zn j)) =
      (fun s => (cz c j s ω : c.Zn j)) + Pi.single (true, x) (Y ω + c.μ () j * D ω : c.Zn j) := fun h => funext fun s => by
    rw [h.eq, Pi.add_apply, Pi.single_apply]; push_cast; rfl
  rw [e h, e h']
  show _ = q.1.a *ᵥ (1 *ᵥ (-(tw x y q).1.b *ᵥ _) + (tw x y q).1.b *ᵥ _) + (q.1.b * (1 + single _ _ _)) *ᵥ _
  rw [one_mulVec, neg_mulVec, mulVec_add (tw x y q).1.b, neg_add_cancel_left, mulVec_mulVec]
  show _ = (q.1.a * ((c.μ () j : c.Zn j) • _)) *ᵥ _ + _
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i1, Matrix.one_mul, smul_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_mulVec, ← mulVec_add]
  congr 1
  funext s
  simp only [add_mulVec, one_mulVec, single_mulVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, Function.update_apply, if_true, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · push_cast; linear_combination -D' ω * z
  · ring

variable (N : c.PartialDegreeName c.V c.σU)
def Gd (j : ℕ) : Prop := ((N.e j).Injective ∧ ∀ y : U.Bk c.σU c.V (N.K j), 2 ≤ U.blockSide (c.Q j) y) ∧ Disjoint (N.I j) (Base (c := c) j)
def ad (j : ℕ) (Y : NameSampleSpace → ℤ) (P : c.σU → PolynomialsIn c.V) : Ren := N.add (fun _ ω α => Y ω • P α) j
variable {N} (z : Gd N j) {Y Y' : NameSampleSpace → ℤ} (d : DependsOn Y (ColumnNameSet c j : Set Name)) {P P' : c.σU → PolynomialsIn c.V}
include z
theorem Gd.off (y) : nm (U.blockSide (c.Q j) y) (N.e j y) ∉ ColumnNameSet c j := fun h => Finset.disjoint_left.1 z.2 (N.mem j y) (columnNames_subset_base h)
include d
theorem Gd.ad (P) : Add (U.blockSide (c.Q j)) (N.e j) (fun ω y => Y ω * (P y.1).coeff (mon y.2)) (ad N j Y P) := by
  obtain ⟨g, a, b⟩ := ex_eq z.1.2 (fun _ _ h => z.1.1 (congrArg Prod.snd h)) d z.off fun r => Equiv.addRight fun y => ((r • P y.1).coeff (mon y.2) : ℤ)
  have := epsilon_spec (p := fun g : Ren => (∀ ω, ∀ a ∉ N.I j, g.1 ω a = ω a) ∧ ∀ ω y, variableMap₂ g (coord (U.blockSide (c.Q j) y) (N.e j y)) ω =
    coord (U.blockSide (c.Q j) y) (N.e j y) ω + ((Y ω • P y.1).coeff (mon y.2) : ℤ)) ⟨g, fun ω n h => a ω n (N.not_mem.1 h), b⟩
  exact ⟨fun ω n h => this.1 ω n (N.not_mem.2 h), this.2⟩
theorem Gd.mul (d' : DependsOn Y' (ColumnNameSet c j : Set Name)) {Y'' P''} (d'' : DependsOn Y'' (ColumnNameSet c j : Set Name)) (e : ∀ ω α, Y'' ω • P'' α = Y ω • P α + Y' ω • P' α) :
    ER.ad N j Y'' P'' = ER.ad N j Y P * ER.ad N j Y' P' := (z.ad d'' _).uniq z.1.2 (by
  convert (z.ad d P).mul (z.ad d' P') (J := ColumnNameSet c j) (fun _ _ e => by simp only [d' e]) z.off using 1
  exact funext₂ fun ω y => (congrArg (fun t : PolynomialsIn c.V => t.coeff (mon y.2)) (e ω y.1)).trans (MvPolynomial.coeff_add _ _ _))
theorem Gd.conj {r : Ren} (k : Renaming r.1 (ColumnNameSet c j)) : r * ER.ad N j Y P * r⁻¹ = ER.ad N j (variableMap₂ r Y) P :=
  ((z.ad d P).conj k z.off).uniq z.1.2 (z.ad (dependsOn_columnNames_rename k d) P)
def Gd.hom : Multiplicative (c.σU → PolynomialsIn c.V) →* Ren := .mk' (fun P => ER.ad N j Y P.toAdd) fun _ _ => z.mul d d d fun _ _ => smul_add _ _ _

end TranscendenceDegreeOne.E.ER
